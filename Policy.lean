/- Soundness of a finite observation policy. Costs are positive in the
planner. The bound below also allows zero-cost questions. -/
namespace Policy
variable {W Q : Type}

inductive Tree (Q : Type) where
  | leaf : Int → Int → Tree Q
  | ask : Q → (Int → Tree Q) → Tree Q

def run (read : W → Q → Int) (price : Q → Nat) (w : W) :
    Tree Q → Nat × Int × Int
  | .leaf a b => (0,a,b)
  | .ask q next =>
    let outcome := run read price w (next (read w q))
    (price q + outcome.1, outcome.2)

inductive Valid (read : W → Q → Int) (price : Q → Nat) (target : W → Int)
    (span : Int) : (W → Prop) → Nat → Tree Q → Prop where
  | stop {s budget a b} (fits : ∀ w, s w → a ≤ target w ∧ target w ≤ b)
      (small : b-a ≤ span) : Valid read price target span s budget (.leaf a b)
  | split {s budget q next} (pay : price q ≤ budget)
      (children : ∀ v, Valid read price target span
        (fun w => s w ∧ read w q = v) (budget-price q) (next v)) :
      Valid read price target span s budget (.ask q next)

theorem sound {read : W → Q → Int} {price : Q → Nat} {target : W → Int}
    {span : Int} {s : W → Prop} {budget : Nat} {tree : Tree Q}
    (cert : Valid read price target span s budget tree) (w : W) (inSet : s w) :
    let r := run read price w tree
    r.1 ≤ budget ∧ r.2.1 ≤ target w ∧ target w ≤ r.2.2 ∧ r.2.2-r.2.1 ≤ span := by
  induction cert with
  | stop fits small =>
    simp only [run]
    exact ⟨Nat.zero_le _, (fits w inSet).1, (fits w inSet).2, small⟩
  | @split s budget q next pay children ih =>
    have h := ih (read w q) ⟨inSet,rfl⟩
    simp only [run]
    exact ⟨by omega,h.2⟩

#print axioms sound
end Policy
