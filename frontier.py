"""Sharp width for every achievable budget. Supply the two boundary jobs for replay."""
from planner import plan


def frontier(design):
    if "max_span" in design:
        raise ValueError("Frontier selects the tolerance itself")
    if not design["rows"]:
        raise ValueError("Need at least one alternative")
    groups = {}
    for row in design["rows"]:
        key = tuple(row[k] for k in design["base"])
        groups.setdefault(key,set()).add(row[design["target"]])
    candidates = sorted({abs(a-b) for g in groups.values() for a in g for b in g})
    cache = {}

    def solve(index):
        if index not in cache:
            d = dict(design,max_span=candidates[index])
            cache[index] = (d,plan(**d))
        return cache[index]

    # The minimum affordable span falls monotonically with available budget.
    # Skip budgets until the next lower width can first be achieved.
    points = []
    budget = 0
    while True:
        left,right = 0,len(candidates)-1
        while left < right:
            middle = (left+right)//2
            _,result = solve(middle)
            if result["feasible"] and result["adaptive_cost"]<=budget:
                right = middle
            else:
                left = middle+1
        d,result = solve(left)
        upper = (d,result)
        lower = None
        if candidates[left]:
            stricter = dict(design,max_span=candidates[left]-1)
            lower = stricter, plan(**stricter)
        points.append((budget,candidates[left],upper,lower))
        if not lower or not lower[1]["feasible"]:
            return points
        budget = lower[1]["adaptive_cost"]
