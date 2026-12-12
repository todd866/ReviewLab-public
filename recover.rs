//! Largest target spread among rows that share one observation.
//! rustc --test recover.rs for the standalone finite tests.
//! The Lean implementation uses all ordered pairs instead of this indexed scan.
use std::collections::BTreeMap;
use std::io::{self, BufRead};

#[derive(Default)]
struct Scan {
    groups: BTreeMap<Vec<i64>, Bounds>,
    // Count pairs of different targets in a group as rows arrive.
    conflicts: u128,
    rows: usize,
    columns: Option<usize>,
}

struct Bounds {
    targets: BTreeMap<i64, usize>,
    count: usize,
    low: i64,
    high: i64,
    left: usize,
    right: usize,
}

impl Scan {
    fn push(&mut self, target: i64, key: Vec<i64>) {
        assert!(!key.is_empty(), "missing observation");
        assert_eq!(*self.columns.get_or_insert(key.len()), key.len());
        self.rows += 1;
        let bounds = self.groups.entry(key).or_insert(Bounds {
            targets: BTreeMap::new(),
            count: 0,
            low: target,
            high: target,
            left: self.rows,
            right: self.rows,
        });
        // Among prior rows with this key, exclude those with the
        // same target. Each unordered pair is counted at its later row.
        let seen = bounds.targets.entry(target).or_default();
        self.conflicts += (bounds.count - *seen) as u128;
        *seen += 1;
        bounds.count += 1;
        if target < bounds.low {
            bounds.low = target;
            bounds.left = self.rows;
        }
        if target > bounds.high {
            bounds.high = target;
            bounds.right = self.rows;
        }
    }
    fn report(&self) -> Option<(u64, usize, usize, usize, usize)> {
        let widest = self
            .groups
            .values()
            .max_by_key(|b| b.high.abs_diff(b.low))?;
        let ambiguous = self.groups.values().filter(|b| b.low != b.high).count();
        Some((
            widest.high.abs_diff(widest.low),
            widest.left,
            widest.right,
            self.groups.len(),
            ambiguous,
        ))
    }
    fn finish(&mut self) {
        if let Some((width, left, right, keys, ambiguous)) = self.report() {
            println!("{width} {left} {right} {keys} {ambiguous} {}", self.conflicts);
        }
        *self = Scan::default();
    }
}

fn main() -> io::Result<()> {
    let mut scan = Scan::default();
    for line in io::stdin().lock().lines() {
        let line = line?;
        let mut fields = line
            .split_whitespace()
            .map(|v| v.parse::<i64>().expect("integer input"));
        match fields.next() {
            Some(target) => scan.push(target, fields.collect()),
            None => scan.finish(),
        }
    }
    scan.finish();
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn one_key_two_extremes() {
        let mut s = Scan::default();
        assert!(s.report().is_none());
        s.push(4, vec![1, 7]);
        s.push(-3, vec![1, 7]);
        s.push(-3, vec![1, 7]);
        s.push(8, vec![1, 6]);
        assert_eq!(s.report(), Some((7, 2, 1, 2, 1)));
        assert_eq!(s.conflicts, 2);
    }

    #[test]
    fn every_binary_partition_of_six_alternatives() {
        for mask in 0..64 {
            let mut coarse = Scan::default();
            let mut refined = Scan::default();
            let rows: Vec<(i64, i64)> = (0..6).map(|i| (i * i - 10, (mask >> i) & 1)).collect();
            let mut max_d = 0;
            let mut pairs = 0;
            for &(t, k) in &rows {
                coarse.push(t, vec![k]);
                refined.push(t, vec![k, t % 3]);
                for &(u, l) in &rows {
                    if k == l && t < u {
                        // Distinct targets in this particular fixture.
                        pairs += 1;
                    }
                    if k == l {
                        max_d = max_d.max(t.abs_diff(u));
                    }
                }
            }
            assert_eq!(coarse.report().unwrap().0, max_d);
            assert_eq!(coarse.conflicts, pairs);
            assert!(refined.conflicts <= coarse.conflicts);
            assert!(refined.report().unwrap().0 <= max_d);
        }
    }

    #[test]
    fn refinement_can_split_pairs_with_unchanged_worst_case() {
        let mut base = Scan::default();
        let mut extra = Scan::default();
        let mut copy = Scan::default();
        for (value, k, f) in [(0, 1, 0), (8, 1, 0), (0, 2, 0), (3, 2, 1), (3, 2, 1)] {
            base.push(value, vec![k]);
            extra.push(value, vec![k, f]);
            copy.push(value, vec![k, k * k]);
        }
        assert_eq!(base.report().unwrap().0, extra.report().unwrap().0);
        assert_eq!(base.conflicts, 3);
        assert_eq!(copy.conflicts, base.conflicts);
        assert_eq!(extra.conflicts, 1);
    }

    #[test]
    fn full_signed_range_cannot_overflow() {
        let mut s = Scan::default();
        s.push(i64::MIN, vec![0]);
        s.push(i64::MAX, vec![0]);
        assert_eq!(s.report().unwrap().0, u64::MAX);
    }

    #[test]
    #[should_panic]
    fn reject_ragged_inputs() {
        let mut s = Scan::default();
        s.push(1, vec![0]);
        s.push(2, vec![0, 1]);
    }
}

#[cfg(test)]
mod rank_tests {
    // Enumerate every hidden prefix length consistent with every subset
    // of disclosed ranks. Compare the full set with the extremal formula.
    #[test]
    fn sharp_rank_bounds_and_next_question() {
        for n in 1usize..=10 {
            for mask in 0..1usize<<n {
                for actual in 0..=n {
                    let visible = |i: usize| mask & (1<<(i-1)) != 0;
                    let lo=(1..=actual).filter(|&i|visible(i)).max().unwrap_or(0);
                    let hi=(actual+1..=n).find(|&i|visible(i)).unwrap_or(n+1)-1;
                    let feasible: Vec<_>=(0..=n).filter(|&k|
                        (1..=n).all(|i| !visible(i) || (i<=k)==(i<=actual))).collect();
                    assert_eq!(feasible,(lo..=hi).collect::<Vec<_>>());
                    if lo<hi {
                        let width=|j:usize| {
                            let left=feasible.iter().filter(|&&k|k<j).count();
                            left.max(feasible.len()-left)-1
                        };
                        let query=(lo+hi+1)/2;
                        assert_eq!(width(query),(hi-lo)/2);
                        assert_eq!(Some(width(query)),(1..=n).map(width).min());
                    }
                }
            }
        }
    }
}
