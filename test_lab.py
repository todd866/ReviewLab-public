import itertools
import json
from pathlib import Path
import unittest

from planner import plan
from ranks import interval


class TestDesign(unittest.TestCase):
    def test_branching(self):
        design=json.loads((Path(__file__).parent/"examples/selector.json").read_text())
        result=plan(**design)
        self.assertEqual((result["fixed_cost"],result["adaptive_cost"]),(5,3))
        self.assertEqual(result["policies"][0]["tree"]["ask"],"mode")
        self.assertEqual(plan(**design,max_span=1)["adaptive_cost"],0)
        del design["costs"]["mode"]
        self.assertEqual(plan(**design),dict(feasible=False,minimum_span=1,witness=[0,2]))

    def test_all_boolean_targets(self):
        keys=("a","b","c")
        costs=dict(a=1,b=2,c=3)
        for mask in range(256):
            rows=[dict(zip(keys,values),t=(mask>>i)&1)
                  for i,values in enumerate(itertools.product((0,1),repeat=3))]
            answer=plan(rows,[],costs,"t")
            tree=answer["policies"][0]["tree"]
            # Independent feasibility search with a fixed budget.
            def possible(group,available,budget):
                if len({r["t"] for r in group})==1:
                    return True
                return any(costs[k]<=budget and all(
                    possible([r for r in group if r[k]==v],available-{k},budget-costs[k])
                    for v in (0,1)) for k in available)
            self.assertEqual(tree["cost"],next(b for b in range(7) if possible(rows,set(keys),b)))
            self.assertLessEqual(tree["cost"],answer["fixed_cost"])
            for row in rows:
                node,spent=tree,0
                while "ask" in node:
                    key=node["ask"]
                    spent+=costs[key]
                    node=next(b["then"] for b in node["branches"] if b["value"]==row[key])
                self.assertEqual(node["interval"],[row["t"]]*2)
                self.assertLessEqual(spent,tree["cost"])

    def test_guards(self):
        for prices in ({"t":1},{"a":0},{"a":True},{"b":1}):
            with self.assertRaises(ValueError):
                plan([dict(t=1,a=0)],[],prices,"t")

    def test_ties(self):
        self.assertEqual(interval(9,{3:2,5:4},3)["next_rank"],4)
        self.assertEqual(interval(5,{3:2},2)["high"],2)
        self.assertEqual(interval(5,{3:2},2,inclusive=True)["low"],3)
