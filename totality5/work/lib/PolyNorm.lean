/-
  lib/PolyNorm.lean — T46 shared library: the normal form of a coefficient list (trailing zeros removed)
  over a commutative ring with decidable equality, and its uniqueness:
    trim         drop trailing zero coefficients
    cf_trim      [x^j] trim l = [x^j] l
    trim_zero    all coefficients zero ⇒ trim l = []
    trim_ceq     equal coefficients ⇒ equal normal forms
    trim_idem    trim (trim l) = trim l
    canon        two normal forms with equal coefficients are equal lists
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ResCoprime

namespace LibPolyNorm
open DetChain LibRing LibPoly LibSylvRes LibResCoprime

variable {R : Type} [DecidableEq R] (K : CRing R)

/-- The one-coefficient normal form. -/
def trimC (c : R) : Decidable (c = K.zero) → List R
  | isTrue _ => []
  | isFalse _ => [c]

/-- Remove trailing zero coefficients. -/
def trim : List R → List R
  | [] => []
  | c :: l => match trim l with
    | [] => trimC K c (decEq c K.zero)
    | t :: ts => c :: t :: ts

theorem trim_cons_nil (c : R) (l : List R) (h : trim K l = []) : trim K (c :: l) = trimC K c (decEq c K.zero) := by
  show (match trim K l with | [] => trimC K c (decEq c K.zero) | t :: ts => c :: t :: ts) = _
  rw [h]

theorem trim_cons_cons (c t : R) (l ts : List R) (h : trim K l = t :: ts) : trim K (c :: l) = c :: t :: ts := by
  show (match trim K l with | [] => trimC K c (decEq c K.zero) | t :: ts => c :: t :: ts) = _
  rw [h]

omit [DecidableEq R] in
theorem cf_trimC (c : R) (d : Decidable (c = K.zero)) (j : Nat) : cf K (trimC K c d) j = cf K [c] j := by
  cases d with
  | isTrue h => cases j with
    | zero => exact h.symm
    | succ j => rfl
  | isFalse _ => rfl

/-- **trim keeps every coefficient.** -/
theorem cf_trim : ∀ (l : List R) (j : Nat), cf K (trim K l) j = cf K l j
  | [], _ => rfl
  | c :: l, j => by
    have ih := cf_trim l
    cases h : trim K l with
    | nil =>
      rw [trim_cons_nil K c l h, cf_trimC]
      cases j with
      | zero => rfl
      | succ j => show K.zero = cf K l j; rw [← ih j, h]; rfl
    | cons t ts =>
      rw [trim_cons_cons K c t l ts h]
      cases j with
      | zero => rfl
      | succ j => show cf K (t :: ts) j = cf K l j; rw [← h, ih j]

theorem trim_zero : ∀ (l : List R), (∀ j, cf K l j = K.zero) → trim K l = []
  | [], _ => rfl
  | c :: l, hz => by
    rw [trim_cons_nil K c l (trim_zero l (fun j => hz (j + 1)))]
    have hc : c = K.zero := hz 0
    generalize decEq c K.zero = d
    cases d with
    | isTrue _ => rfl
    | isFalse hn => exact absurd hc hn

/-- **Equal coefficients give equal normal forms.** -/
theorem trim_ceq : ∀ (a b : List R), CEq K a b → trim K a = trim K b
  | [], b, h => (trim_zero K b (fun j => (h j).symm)).symm
  | a :: as, [], h => trim_zero K (a :: as) h
  | a :: as, b :: bs, h => by
    have hab : a = b := h 0
    have ih := trim_ceq as bs (fun j => h (j + 1))
    show (match trim K as with | [] => trimC K a (decEq a K.zero) | t :: ts => a :: t :: ts)
      = (match trim K bs with | [] => trimC K b (decEq b K.zero) | t :: ts => b :: t :: ts)
    rw [ih, hab]

theorem trim_idem (l : List R) : trim K (trim K l) = trim K l := trim_ceq K _ _ (cf_trim K l)

/-- **Normal forms are determined by their coefficients.** -/
theorem canon (a b : List R) (ha : trim K a = a) (hb : trim K b = b) (h : CEq K a b) : a = b := by
  rw [← ha, ← hb]; exact trim_ceq K a b h

theorem demo_trim : trim LibInt.intR [1, 0, 2, 0, 0] = [1, 0, 2] := by decide

end LibPolyNorm

#print axioms LibPolyNorm.trim_cons_nil
#print axioms LibPolyNorm.trim_cons_cons
#print axioms LibPolyNorm.cf_trimC
#print axioms LibPolyNorm.cf_trim
#print axioms LibPolyNorm.trim_zero
#print axioms LibPolyNorm.trim_ceq
#print axioms LibPolyNorm.trim_idem
#print axioms LibPolyNorm.canon
#print axioms LibPolyNorm.demo_trim
