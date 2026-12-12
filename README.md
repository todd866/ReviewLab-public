# ReviewLab

Which measurement would settle a scientific question at the lowest worst-case cost?

ReviewLab works with a finite set of possible cases. Each case gives a target, observations already available and candidate measurements. A measurement can be useful in one branch and irrelevant in another.

## Try a synthetic example

With Python 3.10 or newer, run the following from the repository root. The planner uses the standard library.

```sh
python3 planner.py examples/selector.json
```

The mode costs one unit to read. Each of two sensors costs two. Reading all three costs five units. Reading the mode first tells you which sensor matters, so the worst-case bill falls to three. Removing the mode leaves two rows with matching readings and opposite targets.

## Describe an experiment

Use the JSON example as a template. Each row contains integer readings and an integer target. Choose units before rounding. Give the names of free observations in `base`, positive integer prices in `costs`, and one distinct field name in `target`. Omitted fields are unavailable. To permit uncertainty, set `max_span` to a nonnegative integer. A leaf spanning [a,b] admits midpoint prediction with worst absolute error (b−a)/2.

The planner partitions cases by the free observations, then tries every splitting measurement. It minimises its price plus the largest remaining branch cost. The fixed comparator chooses a single subset before seeing any readings. Infeasible requests return zero-based witness indices and the smallest attainable width. Runtime can grow exponentially. Use small designs with deterministic readings, additive costs and no hidden acquisition dependencies.

## Check the mathematics

Install Rust and Lean via elan with the pinned toolchain. Run `sh check.sh` for the Python tests, Rust enumeration and Lean checks. No external datasets or Python dependencies are required.

- [Recovery.lean](Recovery.lean) proves identification, finite minimax bounds, erasure criteria and optimal rank splitting.
- [Policy.lean](Policy.lean) proves that a tree satisfying its recursive validity conditions respects its budget and target interval.
- [Certificate.lean](Certificate.lean) replays every reachable branch against the supplied rows and checks that a smaller budget fails for some free observation. An infeasible design must exhibit two indistinguishable rows with incompatible targets. Run `python3 certify.py examples/selector.json` to check a plan.
- [frontier.py](frontier.py) computes the minimum target width at each budget where the answer changes. Call `frontier(design)` with the same input dictionary, omitting `max_span`. Each result includes the budget, width, attainable plan and the test at one tick tighter when applicable.
- [recover.rs](recover.rs) scans integer rows with the target first and a blank line between cases. It reports width, two one-based witness positions, group count, ambiguous group count and conflicting pair count.
- [ranks.py](ranks.py) gives count bounds and an optimal next rank for a monotone threshold on actual order statistics.

These guarantees apply to the supplied alternatives. Test new cases before treating an exact fit as a predictive result.

## What verification covers

At a positive candidate budget the verifier tries to rule out a policy costing one unit less. For each affordable first question, it must find a possible response that still defeats the remaining budget. A pair separated by more than the permitted width prevents stopping immediately. The Lean lower-bound theorem proves that this test excludes every allowed tree at that budget. Prices are nonnegative, so cheaper trees are covered too.

Lean checks the encoded integer problem at runtime. Data preparation, the JSON adapter and the correspondence between the model and a real experiment remain outside the proof. Only adaptive costs and attainable intervals are certified. The auxiliary fixed-list comparison is computed separately. The lower-bound search is exponential and rejects depths over 256. A timeout or a failed check is inconclusive.
