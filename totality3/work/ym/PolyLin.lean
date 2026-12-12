/-
  ym/PolyLin — T45, G56e-4b3: linear combinations of three-level tensors (PolyBox.evNest is linear):
      evNest (lin3 q p A B) = q·evNest A + p·evNest B,   lin3 q p A B = q·A + p·B  (entrywise, Nat-pair coefficients).
  Used to check a tensor family T_reg + z·T_R at the two end values of z on a cell.  Lean 4 core only, no axioms.
-/
import ym.B2Box

namespace PolyLin

open DetChain LibRing PolyBox

variable {R : Type} (K : CRing R)

def lin3 (q p : Nat) (A B : List (List (List (Nat × Nat)))) : List (List (List (Nat × Nat))) :=
  zipAdd add2 (A.map (smul2 q)) (B.map (smul2 p))

theorem ev_lin3 (X1 W1 X2 W2 X3 W3 : R) (n1 n2 n3 q p : Nat) (A B : List (List (List (Nat × Nat)))) :
    evNest K X1 W1 X2 W2 X3 W3 n1 n2 n3 (lin3 q p A B) =
      K.add (K.mul (SU2Char.cN K q) (evNest K X1 W1 X2 W2 X3 W3 n1 n2 n3 A))
        (K.mul (SU2Char.cN K p) (evNest K X1 W1 X2 W2 X3 W3 n1 n2 n3 B)) := by
  unfold evNest lin3
  rw [ev_zip K add2 (ev2 K X2 W2 X3 W3 n2 n3) (hadd2 K X2 W2 X3 W3 n2 n3),
    ev_smul K smul2 (ev2 K X2 W2 X3 W3 n2 n3) (hsm2 K X2 W2 X3 W3 n2 n3),
    ev_smul K smul2 (ev2 K X2 W2 X3 W3 n2 n3) (hsm2 K X2 W2 X3 W3 n2 n3)]

/-- **z-interpolation**: if A + zB ≥ 0 at both ends z = p₁/q₁ and z = p₂/q₂ (as q·A + p·B ≥ 0) and p₁/q₁ ≤ z ≤ p₂/q₂
    with p₁q₂ < p₂q₁, then A + zB ≥ 0. -/
theorem interp (O : YMChain.ORing K) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (A B z : R) (p1 q1 p2 q2 w : Nat)
    (hw : p1 * q2 + (w + 1) = p2 * q1)
    (hlo : O.le (SU2Char.cN K p1) (K.mul (SU2Char.cN K q1) z)) (hhi : O.le (K.mul (SU2Char.cN K q2) z) (SU2Char.cN K p2))
    (ha : O.le K.zero (K.add (K.mul (SU2Char.cN K q1) A) (K.mul (SU2Char.cN K p1) B)))
    (hb : O.le K.zero (K.add (K.mul (SU2Char.cN K q2) A) (K.mul (SU2Char.cN K p2) B))) :
    O.le K.zero (K.add A (K.mul z B)) := by
  have u := O.mul_nonneg _ _ (B2Box.sub_nn K O _ _ hhi) ha
  have v := O.mul_nonneg _ _ (B2Box.sub_nn K O _ _ hlo) hb
  have s := O.add_le_add _ _ _ _ u v
  rw [K.zero_add] at s
  have e : SU2Char.cN K (w + 1) = K.add (K.mul (SU2Char.cN K p2) (SU2Char.cN K q1))
      (K.neg (K.mul (SU2Char.cN K p1) (SU2Char.cN K q2))) := by
    have h := congrArg (SU2Char.cN K) hw
    rw [SU2Char.cN_add K (p1 * q2) (w + 1), SU2CharExp.cN_mul K p1 q2, SU2CharExp.cN_mul K p2 q1] at h
    rw [← h]
    generalize SU2Char.cN K (w + 1) = c; generalize K.mul (SU2Char.cN K p1) (SU2Char.cN K q2) = d
    lib_ring
  have t : O.le K.zero (K.mul (SU2Char.cN K (w + 1)) (K.add A (K.mul z B))) := by
    have eq : K.add (K.mul (K.add (SU2Char.cN K p2) (K.neg (K.mul (SU2Char.cN K q2) z)))
        (K.add (K.mul (SU2Char.cN K q1) A) (K.mul (SU2Char.cN K p1) B)))
        (K.mul (K.add (K.mul (SU2Char.cN K q1) z) (K.neg (SU2Char.cN K p1)))
        (K.add (K.mul (SU2Char.cN K q2) A) (K.mul (SU2Char.cN K p2) B))) =
        K.mul (SU2Char.cN K (w + 1)) (K.add A (K.mul z B)) := by
      rw [e]
      generalize SU2Char.cN K p1 = a1; generalize SU2Char.cN K q1 = b1
      generalize SU2Char.cN K p2 = a2; generalize SU2Char.cN K q2 = b2
      lib_ring
    rw [eq] at s
    exact s
  exact B2Box.nn_cancel K O _ _ (B2Box.pos_succ K O h1 h10 w) t

end PolyLin

#print axioms PolyLin.ev_lin3
#print axioms PolyLin.interp
