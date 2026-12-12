"""Exact worst-case cost of resolving a finite integer-valued target."""
import argparse
import json
from functools import lru_cache
from itertools import combinations
from pathlib import Path


def plan(rows, base, costs, target, max_span=0):
    """Fields absent from base and costs are inaccessible. All costs are additive."""
    fields = tuple(sorted(costs))
    names = (*base, *fields, target)
    if not rows or not all(isinstance(k,str) and k for k in names) or len(set(names)) != len(names):
        raise ValueError("Require alternatives and disjoint named coordinates")
    if type(max_span) is not int or max_span < 0:
        raise ValueError("Expected a nonnegative integer target width")
    if any(type(v) is not int or v<=0 for v in costs.values()):
        raise ValueError("Costs must be positive integers")
    if any(type(r.get(k)) is not int for r in rows for k in names):
        raise ValueError("Missing or noninteger coordinate")
    ids = tuple(range(len(rows)))

    def partition(group, keys):
        blocks = {}
        for i in group:
            key = tuple(rows[i][k] for k in keys)
            blocks.setdefault(key, []).append(i)
        return [(key,tuple(block)) for key,block in sorted(blocks.items())]

    def bounds(group):
        values = [rows[i][target] for i in group]
        return min(values),max(values)

    def width(group):
        low, high = bounds(group)
        return high-low

    finest = partition(ids, (*base,*fields))
    worst = max((block for _,block in finest),key=width)
    span = width(worst)
    if span>max_span:
        extremes = [next(i for i in worst if rows[i][target]==v) for v in bounds(worst)]
        return dict(feasible=False,minimum_span=span,witness=extremes)

    # Each proper split makes the queried field constant in every child.
    # Thus the subset of alternatives alone is a sufficient cache key.
    @lru_cache(None)
    def solve(group):
        if width(group)<=max_span:
            return dict(cost=0,interval=list(bounds(group)))
        best = None
        for name in fields:
            blocks = partition(group,(name,))
            if len(blocks)==1:
                continue
            branches = [{"value":k[0],"then":solve(b)} for k,b in blocks]
            cost = costs[name]+max(b["then"]["cost"] for b in branches)
            if best is None or cost<best["cost"]:
                best = dict(cost=cost,ask=name,branches=branches)
        if best is None:
            raise RuntimeError("No separating measurement despite feasibility")
        return best

    trees = [dict(base=list(key),tree=solve(group)) for key,group in partition(ids,base)]
    adaptive = max(t["tree"]["cost"] for t in trees)
    fixed = min((sum(costs[f] for f in subset),subset)
                for n in range(len(fields)+1) for subset in combinations(fields,n)
                if all(width(b)<=max_span for _,b in partition(ids,(*base,*subset))))
    return dict(feasible=True,minimum_span=span,adaptive_cost=adaptive,
                fixed_cost=fixed[0],fixed_fields=list(fixed[1]),policies=trees)


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("design",type=Path)
    args=cli.parse_args()
    print(json.dumps(plan(**json.loads(args.design.read_text())),indent=2))
