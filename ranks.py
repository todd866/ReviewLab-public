"""Distribution-free counts from one-based order statistics.

Passes must be a prefix of the sorted sample. A supplied order statistic
is an actual observation, never an interpolated quantile or a fitted head.
"""


def interval(n, reported, cutoff, *, inclusive=False):
    if not isinstance(n,int) or n<1:
        raise ValueError("Need a positive sample size")
    lo,hi=0,n
    previous=None
    for rank,value in sorted(reported.items()):
        if not isinstance(rank,int) or not 1<=rank<=n:
            raise ValueError("Invalid one-based rank")
        if previous is not None and value<previous:
            raise ValueError("Order statistics must be nondecreasing")
        if value<cutoff or (inclusive and value==cutoff):
            lo=rank
        else:
            hi=min(hi,rank-1)
        previous=value
    return dict(n=n,low=lo,high=hi,next_rank=(lo+hi+1)//2 if lo<hi else None,
                worst_remaining_width=(hi-lo)//2)


