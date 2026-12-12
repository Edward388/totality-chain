/-
  T139. found/DaCosta — da Costa's Cω as a point: negation is not
  truth-functional; semantics by bivaluations v : formulas → Bool with
    classical ∧, ∨, →;   v a = 0 ⇒ v(¬a) = 1;   v(¬¬a) = 1 ⇒ v a = 1.
  * Excluded middle is valid (every bivaluation), explosion is not:
    an explicit bivaluation with p, ¬p true and q false.
  * Line to LP (T70) / classical (T66): restricting bivaluations to
    truth-functional ¬ gives classical logic.

  Lean 4 core only, hand-written proofs, no axioms.
-/

namespace Found

namespace DaCosta

inductive DF where
  | var : Nat → DF
  | neg : DF → DF
  | and : DF → DF → DF
  | or : DF → DF → DF
  | imp : DF → DF → DF

structure Biv where
  v : DF → Bool
  and_ : ∀ a b, v (.and a b) = (v a && v b)
  or_ : ∀ a b, v (.or a b) = (v a || v b)
  imp_ : ∀ a b, v (.imp a b) = (!v a || v b)
  neg0 : ∀ a, v a = false → v (.neg a) = true
  negneg : ∀ a, v (.neg (.neg a)) = true → v a = true

/-- excluded middle is valid in Cω -/
theorem lem (B : Biv) (a : DF) : B.v (.or a (.neg a)) = true := by
  rw [B.or_]
  cases h : B.v a with
  | true => rfl
  | false => rw [B.neg0 a h]; rfl

def isP0 : DF → Bool
  | .var 0 => true
  | .var (_ + 1) => false
  | .neg _ => false
  | .and _ _ => false
  | .or _ _ => false
  | .imp _ _ => false

def v0 : DF → Bool
  | .var 0 => true
  | .var (_ + 1) => false
  | .neg a => isP0 a || !(v0 a)
  | .and a b => v0 a && v0 b
  | .or a b => v0 a || v0 b
  | .imp a b => !(v0 a) || v0 b

theorem isP0_v0 : (a : DF) → isP0 a = true → v0 a = true
  | .var 0, _ => rfl
  | .var (_ + 1), h => Bool.noConfusion h
  | .neg _, h => Bool.noConfusion h
  | .and _ _, h => Bool.noConfusion h
  | .or _ _, h => Bool.noConfusion h
  | .imp _ _, h => Bool.noConfusion h

def B0 : Biv where
  v := v0
  and_ _ _ := rfl
  or_ _ _ := rfl
  imp_ _ _ := rfl
  neg0 a h := by
    show (isP0 a || !(v0 a)) = true
    rw [h]
    cases isP0 a <;> rfl
  negneg a h := by
    have h' : (isP0 (.neg a) || !(isP0 a || !(v0 a))) = true := h
    cases hp : isP0 a with
    | true => exact isP0_v0 a hp
    | false =>
      rw [hp] at h'
      cases hv : v0 a with
      | true => rfl
      | false => rw [hv] at h'; exact Bool.noConfusion h'

/-- explosion fails: p, ¬p true and q false under B0 -/
theorem no_explosion :
    B0.v (.var 0) = true ∧ B0.v (.neg (.var 0)) = true ∧ B0.v (.var 1) = false :=
  ⟨rfl, rfl, rfl⟩

end DaCosta

end Found

#print axioms Found.DaCosta.lem
#print axioms Found.DaCosta.isP0_v0
#print axioms Found.DaCosta.B0
#print axioms Found.DaCosta.no_explosion
