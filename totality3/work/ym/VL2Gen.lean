/-
  ym/VL2Gen — T45, e8b-L2 (identity in pieces): generic tools for the delta form split into small identities.
  A list of monomials (c, a, b, e) in three atoms is turned into a ring expression (listE, for RingD checks) and
  into a value (sM); eval_listE identifies the two, sM_nn gives nonnegativity at nonnegative atoms.
  piece_low: if  D·C = sM Lp − sM Ln  (D > 0) and 0 ≤ m ≤ m' (m the delta monomial p^i q^l), then
      D·(m·C) ≥ − m'·sM Ln.
  Lean 4 core only, no axioms.
-/
import ym.RingD
import ym.B2Box
import ym.RingDMono

namespace VL2Gen

open DetChain LibRing SU2Char

/-- monomial c · A^a · X^b · x^e as an expression in var 0, var 1, var 2 -/
def monE (t : Nat × Nat × Nat × Nat) : E :=
  .mul (.mul (.mul (.const (Int.ofNat t.1)) (.pow (.var 0) t.2.1)) (.pow (.var 1) t.2.2.1)) (.pow (.var 2) t.2.2.2)

def listE : List (Nat × Nat × Nat × Nat) → E
  | [] => .zero
  | t :: r => .add (monE t) (listE r)

variable {R : Type} (K : CRing R)

def sM (A X x : R) : List (Nat × Nat × Nat × Nat) → R
  | [] => K.zero
  | t :: r => K.add (K.mul (K.mul (K.mul (cN K t.1) (pw K A t.2.1)) (pw K X t.2.2.1)) (pw K x t.2.2.2)) (sM A X x r)

theorem eval_listE (A X x : R) : ∀ L, eval K (asg K [A, X, x]) (listE L) = sM K A X x L
  | [] => rfl
  | t :: r => by
    show K.add (K.mul (K.mul (K.mul (castZ K (Int.ofNat t.1)) (pw K A t.2.1)) (pw K X t.2.2.1)) (pw K x t.2.2.2))
        (eval K (asg K [A, X, x]) (listE r)) = _
    rw [eval_listE A X x r]
    rfl

variable (O : YMChain.ORing K)

theorem sM_nn (h1 : O.le K.zero K.one) (A X x : R) (hA : O.le K.zero A) (hX : O.le K.zero X)
    (hx : O.le K.zero x) : ∀ L, O.le K.zero (sM K A X x L)
  | [] => O.le_refl _
  | t :: r => by
    have m1 := O.mul_nonneg _ _ (B2Box.cN_nn K O h1 t.1) (PolyBox.pw_nn K O h1 A hA t.2.1)
    have m2 := O.mul_nonneg _ _ m1 (PolyBox.pw_nn K O h1 X hX t.2.2.1)
    have m3 := O.mul_nonneg _ _ m2 (PolyBox.pw_nn K O h1 x hx t.2.2.2)
    have s := O.add_le_add _ _ _ _ m3 (sM_nn h1 A X x hA hX hx r)
    rw [K.zero_add] at s
    exact s

/-- **one delta piece**: from D·C = P − N (P, N ≥ 0) and 0 ≤ m ≤ m', D·(m·C) ≥ −(m'·N) -/
theorem piece_low (D C P N m m' : R) (hP : O.le K.zero P) (hN : O.le K.zero N) (hm : O.le K.zero m)
    (hmm : O.le m m') (h : K.mul D C = K.add P (K.neg N)) :
    O.le (K.neg (K.mul m' N)) (K.mul D (K.mul m C)) := by
  have e : K.mul D (K.mul m C) = K.add (K.mul m P) (K.neg (K.mul m N)) := by
    rw [K.mul_comm m C, ← K.mul_assoc, h]
    lib_ring
  rw [e]
  have s1 := O.mul_nonneg _ _ hm hP
  have s2 := RingDMono.neg_le_neg K O _ _ (O.mul_le_mul_right _ _ _ hmm hN)
  have s := O.add_le_add _ _ _ _ s1 s2
  rw [K.zero_add] at s
  exact s

end VL2Gen

#print axioms VL2Gen.eval_listE
#print axioms VL2Gen.sM_nn
#print axioms VL2Gen.piece_low
