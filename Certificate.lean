import Policy
import Lean.Data.Json

/- Finite replay and an independent lower bound for adaptive observations. -/
namespace Certificate
open Policy

structure Row where
  base : List Int
  values : Array Int
  target : Int
  deriving Lean.FromJson

def read (w : Row) (q : Nat) := w.values[q]?.getD 0

def Fits (price : Nat → Nat) (span : Int) (budget : Nat) (t : Tree Nat) (w : Row) : Prop :=
  let r := run read price w t
  r.1 ≤ budget ∧ r.2.1 ≤ w.target ∧ w.target ≤ r.2.2 ∧ r.2.2-r.2.1 ≤ span

def passes (price : Nat → Nat) (span : Int) (budget : Nat) (t : Tree Nat)
    (rows : List Row) : Bool :=
  rows.all fun w =>
    let r := run read price w t
    decide (r.1 ≤ budget ∧ r.2.1 ≤ w.target ∧ w.target ≤ r.2.2 ∧ r.2.2-r.2.1 ≤ span)

theorem replay {price : Nat → Nat} {span : Int} {budget : Nat} {t : Tree Nat}
    {rows : List Row} (ok : passes price span budget t rows = true) :
    ∀ w ∈ rows, Fits price span budget t w := by
  simpa [passes, List.all_eq_true, Fits] using ok

def conflict (rows : List Row) (span : Int) :=
  rows.any fun a => rows.any fun b => decide (a.target - b.target > span)

-- For every affordable first question there must be a possible answer
-- whose remaining subproblem defeats the remaining budget.
def blocked (price : Nat → Nat) (qs : List Nat) (span : Int) :
    Nat → Nat → List Row → Bool
  | 0, _, _ => false
  | fuel+1, budget, rows =>
    conflict rows span && qs.all fun q =>
      decide (budget < price q) || rows.any fun a =>
        blocked price qs span fuel (budget-price q)
          (rows.filter fun w => read w q == read a q)

inductive Allowed (qs : List Nat) : Tree Nat → Prop where
  | leaf (a b) : Allowed qs (.leaf a b)
  | ask {q next} (legal : q ∈ qs) (children : ∀ i, Allowed qs (next i)) :
      Allowed qs (.ask q next)

theorem lower_bound {price : Nat → Nat} {qs : List Nat} {span : Int}
    {fuel budget : Nat} {rows : List Row} {t : Tree Nat}
    (bad : blocked price qs span fuel budget rows = true)
    (legal : Allowed qs t) (ok : ∀ w ∈ rows, Fits price span budget t w) : False := by
  induction fuel generalizing budget rows t with
  | zero => simp [blocked] at bad
  | succ fuel ih =>
    simp only [blocked, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
      decide_eq_true_eq, List.any_eq_true, conflict] at bad
    obtain ⟨⟨x,hx,y,hy,gap⟩,all⟩ := bad
    cases legal with
    | leaf a b =>
      have ax := ok x hx
      have ay := ok y hy
      simp only [Fits,run] at ax ay
      omega
    | @ask q next mem children =>
      rcases all q mem with h | ⟨z,_,sub⟩
      · have ax := ok x hx
        simp only [Fits,run] at ax
        omega
      · apply ih sub (children (read z q))
        intro w hw
        simp only [List.mem_filter,beq_iff_eq] at hw
        have aw := ok w hw.1
        simp only [Fits,run,hw.2] at aw
        unfold Fits
        exact ⟨by omega,aw.2⟩

theorem indistinguishable (price : Nat → Nat) (span : Int) (budget : Nat)
    (t : Tree Nat) (x y : Row) (same : x.values = y.values)
    (gap : x.target - y.target > span)
    (hx : Fits price span budget t x) (hy : Fits price span budget t y) : False := by
  have eq : run read price x t = run read price y t := by
    clear hx hy
    induction t with
    | leaf => rfl
    | ask q next ih =>
      have e : read x q = read y q := by simp [read,same]
      simp only [run,e,ih]
  unfold Fits at hx hy
  rw [eq] at hx
  omega

#print axioms replay
#print axioms lower_bound
#print axioms indistinguishable
end Certificate

namespace Certificate
open Lean Policy

structure Job where
  rows : List Row
  prices : Array Nat
  span : Int
  budget : Nat
  policies : List (List Int × Json)
  witness : List Nat
  deriving FromJson

-- A missing observation must never silently fall back to a valid answer.
def decode (n : Nat) : Nat → Json → Except String (Tree Nat)
  | 0, _ => .error "too many queries"
  | fuel+1, j => do
    if let .ok leaf := j.getObjVal? "interval" then
      let [a,b] ← (fromJson? leaf : Except String (List Int)) | throw "invalid leaf"
      return .leaf a b
    let q : Nat ← fromJson? (← j.getObjVal? "field")
    unless q < n do throw "field outside allowed list"
    let children : List (Int × Json) ← fromJson? (← j.getObjVal? "branches")
    let mut options : List (Int × Tree Nat) := []
    for (v,child) in children do
      if options.any (fun p => p.1 == v) then throw "duplicate answer"
      options := (v,← decode n fuel child) :: options
    return .ask q fun v => (options.lookup v).getD (.leaf 1 0)

def check (j : Job) : Except String Unit := do
  let n := j.prices.size
  let price := fun q : Nat => j.prices[q]?.getD 0
  if j.rows.isEmpty || j.span < 0 || j.prices.contains 0 ||
     j.rows.any (fun w => w.values.size != n) then throw "invalid inputs"
  if let [i,k] := j.witness then
    unless j.policies.isEmpty do throw "contradictory certificate"
    let some a := j.rows[i]? | throw "missing first witness"
    let some b := j.rows[k]? | throw "missing second witness"
    unless a.base == b.base && a.values == b.values && b.target-a.target > j.span do
      throw "invalid impossibility witness"
    return ()
  unless j.witness.isEmpty do throw "bad witness length"
  let keys := (j.rows.map Row.base).eraseDups
  unless keys.length == j.policies.length do throw "wrong policy count"
  let mut lower := j.budget == 0
  for key in keys do
    let some raw := j.policies.lookup key | throw "missing policy"
    let t ← decode n (n+1) raw
    let group := j.rows.filter (fun w => w.base == key)
    unless passes price j.span j.budget t group do throw "incorrect leaf or excessive cost"
    if !lower then
      let minCost := j.prices.foldl min (max j.budget 1)
      let fuel := (j.budget-1)/minCost + 1
      if fuel > 256 then throw "budget search exceeds depth limit"
      lower := blocked price (List.range n) j.span fuel (j.budget-1) group
  unless lower do throw "cheaper policy possible or lower bound unproved"

end Certificate

def main : IO Unit := do
  let input ← IO.getStdin
  let mut count := 0
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    match Lean.Json.parse line >>= Lean.fromJson? >>= Certificate.check with
    | .error msg => throw (IO.userError s!"case {count+1}: {msg}")
    | .ok () => count := count+1
  if count == 0 then throw (IO.userError "no jobs")
  IO.println s!"Verified {count} plans or impossibility witnesses"
