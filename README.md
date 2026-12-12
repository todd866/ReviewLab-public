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
- [Policy.lean](Policy.lean) proves that a tree satisfying its recursive validity conditions respects its budget and target interval. The Python optimiser does not emit Lean certificates. Its optimality is tested independently on all 256 binary functions of three bits.
- [recover.rs](recover.rs) scans integer rows with the target first and a blank line between cases. It reports width, two one-based witness positions, group count, ambiguous group count and conflicting pair count.
- [ranks.py](ranks.py) gives count bounds and an optimal next rank for a monotone threshold on actual order statistics.

These guarantees apply to the supplied alternatives. Test new cases before treating an exact fit as a predictive result.
