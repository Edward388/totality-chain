/-
  bsd/TorHeight.lean — T39 goal G906a4-1: translation by a 2-torsion point raises the naive height at most by a factor
  depending only on n, as exact squared inequalities over any commutative ring with a positive cone.
  For P = (x, y) on E_n: y² = x³ − n²x with x = u/e (e = d²), the x-coordinate of P + T (bsd/TorTrans) is
      T = (0, 0):   x′ = −n²e/u                          T = (n, 0):   x′ = n(u + ne)/(u − ne)
      T = (−n, 0):  x′ = n(ne − u)/(u + ne)
  With M ≥ u², M ≥ e² (M = H(P)², H the naive height of the unreduced fraction), each new numerator and denominator
  N satisfies N² ≤ C(n)·M: for T = (±n, 0) through the exact identity
      (n(u + ne))² + (n(u − ne))² = 2n²(u² + n²e²),
  so N² ≤ 2n²(1 + n²)·M for the numerators and ≤ 2(1 + n²)·M for the denominators; for T = (0, 0), N² ≤ n⁴·M.
  (Reducing the fraction only lowers the height, so H(P + T)² ≤ C(n)·H(P)².)
    par_id        the identity above            sum_le        u² + n²e² ≤ (1 + n²)M
    numA_le, denA_le, numB_le, denB_le, numO_le
  Lean 4 core plus NSChain (Cone, Le) and ns/DyadicLarge (le_add', le_mul_nn).
-/
import ns.DyadicLarge
import lib.RingTac

namespace TorHeight
open DetChain NSChain LibRing DyadicLarge

section Gen
variable {R : Type} (K : CRing R) (P : Cone K)

theorem par_id (n u e : R) :
    K.add (K.mul (K.mul n (K.add u (K.mul n e))) (K.mul n (K.add u (K.mul n e))))
      (K.mul (K.mul n (K.add u (K.neg (K.mul n e)))) (K.mul n (K.add u (K.neg (K.mul n e)))))
    = K.mul (K.add (K.mul n n) (K.mul n n)) (K.add (K.mul u u) (K.mul (K.mul n n) (K.mul e e))) := by
  lib_ring

theorem sum_le (n u e M : R) (hu : Le K P (K.mul u u) M) (he : Le K P (K.mul e e) M) :
    Le K P (K.add (K.mul u u) (K.mul (K.mul n n) (K.mul e e))) (K.add M (K.mul (K.mul n n) M)) :=
  le_add' K P _ _ _ _ hu (le_mul_nn K P _ _ _ (P.nn_sq n) he)

/-- x ≤ x + y² -/
theorem le_sq_add (x y z : R) (h : K.add x (K.mul y y) = z) : Le K P x z := ⟨K.mul y y, P.nn_sq y, h⟩

/-- T = (n, 0), numerator: (n(u + ne))² ≤ 2n²(1 + n²)M. -/
theorem numA_le (n u e M : R) (hu : Le K P (K.mul u u) M) (he : Le K P (K.mul e e) M) :
    Le K P (K.mul (K.mul n (K.add u (K.mul n e))) (K.mul n (K.add u (K.mul n e))))
      (K.mul (K.add (K.mul n n) (K.mul n n)) (K.add M (K.mul (K.mul n n) M))) :=
  le_trans' K P _ _ _ (le_sq_add K P _ _ _ (par_id K n u e))
    (le_mul_nn K P _ _ _ (P.nn_add _ _ (P.nn_sq n) (P.nn_sq n)) (sum_le K P n u e M hu he))

/-- T = (−n, 0), denominator: (u + ne)² ≤ 2(1 + n²)M. -/
theorem denB_le (n u e M : R) (hu : Le K P (K.mul u u) M) (he : Le K P (K.mul e e) M) :
    Le K P (K.mul (K.add u (K.mul n e)) (K.add u (K.mul n e)))
      (K.mul (K.add K.one K.one) (K.add M (K.mul (K.mul n n) M))) := by
  have e1 : K.add (K.mul (K.add u (K.mul n e)) (K.add u (K.mul n e)))
      (K.mul (K.add u (K.neg (K.mul n e))) (K.add u (K.neg (K.mul n e))))
      = K.mul (K.add K.one K.one) (K.add (K.mul u u) (K.mul (K.mul n n) (K.mul e e))) := by lib_ring
  have h1 : P.nn (K.add K.one K.one) := by
    have o : P.nn (K.mul K.one K.one) := P.nn_sq K.one
    have e2 : K.mul K.one K.one = K.one := by lib_ring
    rw [e2] at o
    exact P.nn_add _ _ o o
  exact le_trans' K P _ _ _ (le_sq_add K P _ _ _ e1) (le_mul_nn K P _ _ _ h1 (sum_le K P n u e M hu he))

/-- T = (n, 0), denominator: (u − ne)² ≤ 2(1 + n²)M (denB_le with n ↦ −n). -/
theorem denA_le (n u e M : R) (hu : Le K P (K.mul u u) M) (he : Le K P (K.mul e e) M) :
    Le K P (K.mul (K.add u (K.neg (K.mul n e))) (K.add u (K.neg (K.mul n e))))
      (K.mul (K.add K.one K.one) (K.add M (K.mul (K.mul n n) M))) := by
  have h := denB_le K P (K.neg n) u e M hu he
  have e1 : K.add u (K.mul (K.neg n) e) = K.add u (K.neg (K.mul n e)) := by lib_ring
  have e2 : K.mul (K.neg n) (K.neg n) = K.mul n n := by lib_ring
  rw [e1, e2] at h
  exact h

/-- T = (−n, 0), numerator: (n(ne − u))² ≤ 2n²(1 + n²)M. -/
theorem numB_le (n u e M : R) (hu : Le K P (K.mul u u) M) (he : Le K P (K.mul e e) M) :
    Le K P (K.mul (K.mul n (K.add (K.mul n e) (K.neg u))) (K.mul n (K.add (K.mul n e) (K.neg u))))
      (K.mul (K.add (K.mul n n) (K.mul n n)) (K.add M (K.mul (K.mul n n) M))) := by
  have h := numA_le K P (K.neg n) u e M hu he
  have e1 : K.mul (K.mul (K.neg n) (K.add u (K.mul (K.neg n) e))) (K.mul (K.neg n) (K.add u (K.mul (K.neg n) e)))
      = K.mul (K.mul n (K.add (K.mul n e) (K.neg u))) (K.mul n (K.add (K.mul n e) (K.neg u))) := by lib_ring
  have e2 : K.mul (K.neg n) (K.neg n) = K.mul n n := by lib_ring
  rw [e1, e2] at h
  exact h

/-- T = (0, 0), numerator: (n²e)² ≤ n⁴M. -/
theorem numO_le (n e M : R) (he : Le K P (K.mul e e) M) :
    Le K P (K.mul (K.neg (K.mul (K.mul n n) e)) (K.neg (K.mul (K.mul n n) e)))
      (K.mul (K.mul (K.mul n n) (K.mul n n)) M) := by
  have h := le_mul_nn K P _ _ _ (P.nn_sq (K.mul n n)) he
  have e1 : K.mul (K.mul (K.mul n n) (K.mul n n)) (K.mul e e)
      = K.mul (K.neg (K.mul (K.mul n n) e)) (K.neg (K.mul (K.mul n n) e)) := by lib_ring
  rw [e1] at h
  exact h

end Gen
end TorHeight

#print axioms TorHeight.par_id
#print axioms TorHeight.sum_le
#print axioms TorHeight.le_sq_add
#print axioms TorHeight.numA_le
#print axioms TorHeight.denB_le
#print axioms TorHeight.denA_le
#print axioms TorHeight.numB_le
#print axioms TorHeight.numO_le
