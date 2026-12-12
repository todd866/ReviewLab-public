/-!
Observation and recovery, pure Lean 4.
Run with the toolchain in this directory. Input lines contain an integer
target followed by the selected observation coordinates for each alternative.
A blank line separates comparisons. Coordinates are encoded by the adapter.
-/
namespace Recovery

variable {World Signal Target : Type}

/-- The target is constant on each set of indistinguishable worlds. -/
def Identifies (observe : World → Signal) (target : World → Target) :=
  ∀ x y, observe x = observe y → target x = target y

/-- Only attainable signals need a decoder. This also covers empty domains. -/
def Image (observe : World → Signal) := { s : Signal // ∃ x, observe x = s }

def measured (observe : World → Signal) (x : World) : Image observe :=
  ⟨observe x, x, rfl⟩

theorem decoder_iff (observe : World → Signal) (target : World → Target) :
    Identifies observe target ↔
    ∃ decode : Image observe → Target, ∀ x, decode (measured observe x) = target x := by
  constructor
  · intro h
    refine ⟨fun s => target (Classical.choose s.property), ?_⟩
    intro x
    exact h _ x (Classical.choose_spec (measured observe x).property)
  · rintro ⟨decode, h⟩ x y e
    have same : measured observe x = measured observe y := Subtype.ext e
    rw [← h x, ← h y, same]

theorem extra_coordinate {More : Type} {observe : World → Signal} {target : World → Target}
    (extra : World → More) (h : Identifies observe target) :
    Identifies (fun x => (observe x, extra x)) target := by
  intro x y e
  exact h x y (congrArg Prod.fst e)

theorem lost_information {Output : Type} {observe : World → Signal} {target : World → Target}
    (post : Signal → Output) (h : ¬ Identifies observe target) :
    ¬ Identifies (post ∘ observe) target := by
  intro decoder
  exact h fun x y e => decoder x y (congrArg post e)

/-- Two equal readings put a lower bound on the worst *absolute* error
    of any single-valued decoder, without a distribution over the two. -/
theorem unavoidable (observe : World → Signal) (target : World → Rat)
    (decode : Signal → Rat) (x y : World) (same : observe x = observe y) (e : Rat)
    (low : decode (observe x) - target x ≤ e)
    (high : target y - decode (observe y) ≤ e) :
    target y - target x ≤ 2*e := by
  rw [same] at low
  grind

theorem midpoint (lo hi value : Rat) (a : lo ≤ value) (b : value ≤ hi) :
    (lo+hi)/2 - value ≤ (hi-lo)/2 ∧ value - (lo+hi)/2 ≤ (hi-lo)/2 := by
  grind

structure Row where
  target : Int
  key : List Int
deriving Inhabited

def gap (x y : Row) : Nat :=
  if x.key = y.key then (x.target - y.target).natAbs else 0

def widthAt (x : Row) : List Row → Nat
  | [] => 0
  | y :: ys => max (gap x y) (widthAt x ys)

def widthOf (xs : List Row) : List Row → Nat
  | [] => 0
  | x :: rest => max (widthAt x xs) (widthOf xs rest)

def width (xs : List Row) := widthOf xs xs

theorem at_bound (x : Row) (xs : List Row) (d : Nat) :
    widthAt x xs ≤ d ↔ ∀ y ∈ xs, gap x y ≤ d := by
  induction xs with
  | nil => simp [widthAt]
  | cons y ys ih => simp [widthAt,Nat.max_le,ih]

theorem all_bound (xs ys : List Row) (d : Nat) :
    widthOf xs ys ≤ d ↔ ∀ x ∈ ys, ∀ y ∈ xs, gap x y ≤ d := by
  induction ys with
  | nil => simp [widthOf]
  | cons y ys ih => simp [widthOf,Nat.max_le,at_bound,ih]

theorem exact_bound (xs : List Row) (d : Nat) :
    width xs ≤ d ↔ ∀ x ∈ xs, ∀ y ∈ xs, x.key = y.key → (x.target-y.target).natAbs ≤ d := by
  rw [width,all_bound]
  constructor
  · intro h x hx y hy same
    simpa [gap,same] using h x hx y hy
  · intro h x hx y hy
    unfold gap
    split
    · exact h x hx y hy ‹_›
    · omega

theorem zero_iff (xs : List Row) :
    width xs = 0 ↔ ∀ x ∈ xs, ∀ y ∈ xs, x.key = y.key → x.target = y.target := by
  have h := exact_bound xs 0
  constructor
  · intro hz x hx y hy same
    have := h.mp (by omega) x hx y hy same
    omega
  · intro ha
    suffices width xs ≤ 0 by omega
    apply h.mpr
    intro x hx y hy same
    have := ha x hx y hy same
    omega

/-- Adding an observation cannot increase the width on the same sample. -/
theorem refine_bound (xs : List Row) (extra : Row → Int) :
    width (xs.map (fun r => { r with key := extra r :: r.key })) ≤ width xs := by
  apply (exact_bound _ _).mpr
  intro a ha b hb same
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hb
  exact (exact_bound xs _).mp (Nat.le_refl _) x hx y hy (List.cons.inj same).2

/-- Any inhabited finite observation class has a largest target. -/
theorem largest (xs : List Row) (k : List Int) (h : ∃ x ∈ xs, x.key = k) :
    ∃ z ∈ xs, z.key = k ∧ ∀ x ∈ xs, x.key = k → x.target ≤ z.target := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    by_cases t : ∃ x ∈ xs, x.key = k
    · obtain ⟨z,hz,eq,top⟩ := ih t
      by_cases b : a.key = k ∧ z.target ≤ a.target
      · refine ⟨a,List.mem_cons_self, b.1, ?_⟩
        intro x hx e
        rcases List.mem_cons.mp hx with rfl|m
        · omega
        · exact Int.le_trans (top x m e) b.2
      · refine ⟨z,List.mem_cons_of_mem _ hz,eq,?_⟩
        intro x hx e
        rcases List.mem_cons.mp hx with rfl|m
        · have : ¬ z.target ≤ x.target := fun p => b ⟨e,p⟩
          omega
        · exact top x m e
    · have e : a.key = k := by
        obtain ⟨x,hx,hk⟩ := h
        rcases List.mem_cons.mp hx with rfl|m
        · exact hk
        · exact False.elim (t ⟨x,m,hk⟩)
      refine ⟨a,List.mem_cons_self,e,?_⟩
      intro x hx ex
      rcases List.mem_cons.mp hx with rfl|m
      · omega
      · exact False.elim (t ⟨x,m,ex⟩)

/-- Work in doubled units to let the optimal prediction lie halfway
    between two integer ticks. The decoder sees only the recorded key. -/
def CanDecode (xs : List Row) (d : Nat) :=
  ∃ f : List Int → Int, ∀ x ∈ xs,
    (f x.key - 2*x.target).natAbs ≤ d

theorem minimax (xs : List Row) (d : Nat) : CanDecode xs d ↔ width xs ≤ d := by
  rw [exact_bound]
  constructor
  · rintro ⟨f,h⟩ x hx y hy e
    have a := h x hx
    have b := h y hy
    rw [e] at a
    omega
  · intro h
    have localFit (k : List Int) :
        ∃ p : Int, ∀ x ∈ xs, x.key = k → (p - 2*x.target).natAbs ≤ d := by
      by_cases t : ∃ x ∈ xs, x.key = k
      · obtain ⟨z,hz,eq,top⟩ := largest xs k t
        refine ⟨2*z.target-d,?_⟩
        intro x hx e
        have a := h x hx z hz (e.trans eq.symm)
        have b := top x hx e
        omega
      · exact ⟨0,fun x hx e => False.elim (t ⟨x,hx,e⟩)⟩
    exact ⟨fun k => Classical.choose (localFit k),
      fun x hx => Classical.choose_spec (localFit x.key) x hx rfl⟩

/-- Count unordered pairs of row *positions*. Equal copies of the same
    observation can still conflict with other observations. No probability
    distribution on the alternatives is assumed. -/
def conflict (x y : Row) : Nat :=
  if x.key = y.key ∧ x.target ≠ y.target then 1 else 0

def across (x : Row) : List Row → Nat
  | [] => 0
  | y::ys => conflict x y + across x ys

def conflicts : List Row → Nat
  | [] => 0
  | x::xs => across x xs + conflicts xs

theorem across_zero (x : Row) (xs : List Row) :
    across x xs = 0 ↔ ∀ y ∈ xs, x.key = y.key → x.target = y.target := by
  induction xs with
  | nil => simp [across]
  | cons y ys ih => simp [across, conflict, ih]

theorem conflicts_zero (xs : List Row) :
    conflicts xs = 0 ↔ ∀ x ∈ xs, ∀ y ∈ xs, x.key = y.key → x.target = y.target := by
  induction xs with
  | nil => simp [conflicts]
  | cons x xs ih =>
    rw [conflicts, Nat.add_eq_zero_iff, across_zero, ih]
    simp only [List.forall_mem_cons]
    grind

theorem exact_recovery (xs : List Row) :
    conflicts xs = 0 ↔ CanDecode xs 0 := by
  rw [conflicts_zero, minimax, Nat.le_zero, zero_iff]

def add (f : Row → Int) (x : Row) : Row := {x with key := f x :: x.key}

/-- Count the conflicting pairs that a proposed extra coordinate separates. -/
def splitPair (f : Row → Int) (x y : Row) := if f x = f y then 0 else conflict x y

def splitAcross (f : Row → Int) (x : Row) : List Row → Nat
  | [] => 0
  | y :: ys => splitPair f x y + splitAcross f x ys

def separated (f : Row → Int) : List Row → Nat
  | [] => 0
  | x :: xs => splitAcross f x xs + separated f xs

theorem split_one (f : Row → Int) (x y : Row) :
    conflict (add f x) (add f y) + splitPair f x y = conflict x y := by
  simp only [conflict, splitPair, add, List.cons.injEq]
  grind

theorem split_row (f : Row → Int) (x : Row) (xs : List Row) :
    across (add f x) (xs.map (add f)) + splitAcross f x xs = across x xs := by
  induction xs with
  | nil => simp [across, splitAcross]
  | cons y ys ih =>
    simp only [List.map_cons, across, splitAcross]
    have := split_one f x y
    omega

theorem split_total (f : Row → Int) (xs : List Row) :
    conflicts (xs.map (add f)) + separated f xs = conflicts xs := by
  induction xs with
  | nil => simp [conflicts, separated]
  | cons x xs ih =>
    simp only [List.map_cons, conflicts, separated]
    have := split_row f x xs
    omega

theorem derived_row (g : List Int → Int) (x : Row) (xs : List Row) :
    splitAcross (fun r => g r.key) x xs = 0 := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    simp only [splitAcross, splitPair, conflict, ih]
    grind

/-- Logging any deterministic statistic of the original reading gives no
    extra distinction, even if it has higher numerical precision. -/
theorem derived_adds_nothing (g : List Int → Int) (xs : List Row) :
    conflicts (xs.map (add (fun r => g r.key))) = conflicts xs := by
  have h : separated (fun r => g r.key) xs = 0 := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [separated, derived_row, ih]
  simpa [h] using split_total (fun r => g r.key) xs


/-- A loss of fields defeats recovery exactly when it hides every
difference for some pair with different targets and equal base readings.
Multiple fields may share one source, represented by the same loss mask. -/
theorem erasure_iff {Field : Type} (base : World → Signal)
    (read : World → Field → Int) (target : World → Target) (lost : Field → Bool) :
    ¬ Identifies (fun w => (base w, fun i => if lost i then (0:Int) else read w i)) target ↔
      ∃ x y, base x = base y ∧ target x ≠ target y ∧
        ∀ i, read x i ≠ read y i → lost i = true := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro he
    apply h
    intro x y same
    apply Classical.byContradiction
    intro diff
    apply he
    refine ⟨x, y, congrArg Prod.fst same, diff, ?_⟩
    intro i hi
    have e := congrFun (congrArg Prod.snd same) i
    cases eq : lost i
    · simp only [eq, Bool.false_eq_true, ↓reduceIte] at e
      exact False.elim (hi e)
    · rfl
  · rintro ⟨x,y,hb,ht,h⟩ unique
    apply ht
    apply unique x y
    refine Prod.ext hb ?_
    funext i
    by_cases e : read x i = read y i
    · simp [e]
    · simp [h i e]

-- A single noisy reading can be identical in both alternatives exactly
-- when the two closed uncertainty intervals intersect.
theorem collision (x y e : Rat) (h : x ≤ y) :
    (∃ z, x-e ≤ z ∧ z ≤ x+e ∧ y-e ≤ z ∧ z ≤ y+e) ↔ y-x ≤ 2*e := by
  constructor
  · rintro ⟨_,_,a,b,_⟩
    grind
  · intro small
    exact ⟨(x+y)/2, by grind, by grind, by grind, by grind⟩

-- With fixed perturbation, two invertible two-mode problems may have
-- sharply different recovered displacements even for nearby coefficients.
theorem inverse_gap (p q s e u v : Rat)
    (a : (p-q)*u=e) (b : (p-s)*v=e) :
    (p-s)*(p-q)*(v-u)=e*(s-q) := by grind

-- For a conservative completion interval [r+s, r+cap-e] in counts,
-- both conditions are necessary as well as sufficient over that interval.
theorem followup_positive (r s cap e hi : Nat) (ok : s+e ≤ cap) :
    (∀ k : Nat, s ≤ k → k+e ≤ cap → hi < r+k) ↔ hi < r+s := by
  constructor
  · intro h
    exact h s (by omega) ok
  · intros
    omega

theorem followup_negative (r s cap e lo : Nat) (ok : s+e ≤ cap) :
    (∀ k : Nat, s ≤ k → k+e ≤ cap → r+k < lo) ↔ r+cap < lo+e := by
  constructor
  · intro h
    have bound := h (cap-e) (by omega) (by omega)
    omega
  · intros
    omega

-- A prefix of k passes agrees with the disclosed ranks precisely
-- when k lies between the last pass and the first failure minus one.
-- The sentinels zero and n+1 cover missing endpoints.
theorem feasible_prefix (n lo hi k : Nat) (seen : Nat → Prop)
    (bounds : lo ≤ hi ∧ hi ≤ n)
    (left : lo = 0 ∨ seen lo) (right : hi = n ∨ seen (hi+1))
    (gap : ∀ i, seen i → i ≤ lo ∨ hi < i) :
    (k ≤ n ∧ ∀ i, seen i → (i ≤ k ↔ i ≤ lo)) ↔ lo ≤ k ∧ k ≤ hi := by
  constructor
  · rintro ⟨_,agree⟩
    constructor
    · rcases left with h | h
      · omega
      · exact (agree lo h).mpr (by omega)
    · rcases right with h | h
      · omega
      · have a := agree (hi+1) h
        omega
  · intro h
    refine ⟨by omega, ?_⟩
    intro i hi'
    have a := gap i hi'
    omega

-- Asking whether rank j passes leaves widths j-1-lo and hi-j.
theorem minimax_rank (lo hi j : Nat) (a : lo < j) (b : j ≤ hi) :
    let mid := (lo+hi+1)/2
    lo < mid ∧ mid ≤ hi ∧
    max (mid-1-lo) (hi-mid) = (hi-lo)/2 ∧
    (hi-lo)/2 ≤ max (j-1-lo) (hi-j) := by
  dsimp
  omega

def readRow (s : String) : Row :=
  match (s.splitOn " ").map String.toInt! with
  | [] => panic! "expected a target"
  | t :: k => ⟨t,k⟩

end Recovery

def main : IO Unit := do
  let input ← IO.getStdin
  let mut rows : List Recovery.Row := []
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    if line.trimAscii.isEmpty then
      if !rows.isEmpty then IO.println s!"{Recovery.width rows} {Recovery.conflicts rows}"
      rows := []
    else
      rows := Recovery.readRow line.trimAscii.toString :: rows
  if !rows.isEmpty then IO.println s!"{Recovery.width rows} {Recovery.conflicts rows}"
