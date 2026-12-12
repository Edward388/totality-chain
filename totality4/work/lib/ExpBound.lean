/-
  lib/ExpBound.lean — T46 shared library: the exponential partial sums are bounded on |x| ≤ 1
  (ordered field, 1 ≠ 0).
    inv_le                  c ≠ 0, c ≥ 0, c t − 1 ≥ 0 ⇒ 1/c ≤ t
    le_mul2                 0 ≤ a ≤ A, 0 ≤ b ≤ B ⇒ a b ≤ A B
    et_one_le               1^(k+1)/(k+1)! ≤ (1/2)^k
    es_bound                |x| ≤ 1 ⇒ |Σ_{k<n} x^k/k!| ≤ 3  (majorant cb: 1, 1, 1/2, 1/4, …; Σ cb ≤ 1 + 2)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ExpUnif
import lib.GeomSumLim

namespace LibExpBound
open DetChain LibRing LibCS LibGron LibCauchy LibIVTRoot LibExpCauchy LibSConvPoly LibGeomSumLim

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P) (h10 : K.one ≠ K.zero)

theorem inv_le {c t : R} (hc : P.nn c) (h0 : c ≠ K.zero) (ht : P.nn (sub K (K.mul c t) K.one)) :
    le K P (F.inv c) t := by
  have mi := F.mul_inv c h0
  have t1 := P.nn_mul _ _ (LibOF.nn_inv K P F c hc h0) ht
  show P.nn (sub K t (F.inv c))
  have q : K.mul (F.inv c) (sub K (K.mul c t) K.one) = sub K t (F.inv c) := by
    unfold sub; lib_lc K [mi] [t]
  rw [q] at t1; exact t1

theorem le_mul2 {a A b B : R} (ha : P.nn a) (hb : P.nn b) (hA : le K P a A) (hB : le K P b B) :
    le K P (K.mul a b) (K.mul A B) := by
  have hA0 : P.nn A := by
    have t := P.nn_add _ _ ha hA
    rw [show K.add a (sub K A a) = A by unfold sub; lib_ring] at t; exact t
  have m1 := le_mul_left K P ha hB
  have m2 := le_mul_left K P (P.nn_mul _ _ hb (LibOF.nn_one K P)) hA
  rw [show K.mul (K.mul b K.one) a = K.mul a b by lib_ring,
    show K.mul (K.mul b K.one) A = K.mul A b by lib_ring] at m2
  have m3 := le_mul_left K P hA0 hB
  exact le_trans K P m2 m3

include P F h10 in
theorem castN_ne (n : Nat) : castN K (n + 1) ≠ K.zero := fun z => by
  have z' : K.add K.one (castN K n) = K.zero := z
  have q : K.neg (castN K n) = K.one := by lib_lc K [z'] [K.neg K.one]
  have hc0 : castN K n = K.zero :=
    F.antisymm _ (LibOF.nn_castN K P n) (by rw [q]; exact LibOF.nn_one K P)
  apply h10
  rw [hc0] at z'
  rw [show K.one = K.add K.one K.zero by lib_ring]
  exact z'

include h10 in
theorem et_one_nn : ∀ k, P.nn (et K P F K.one k)
  | 0 => LibOF.nn_one K P
  | k + 1 => P.nn_mul _ _ (P.nn_mul _ _ (et_one_nn k) (LibOF.nn_one K P))
      (LibOF.nn_inv K P F _ (LibOF.nn_castN K P (k + 1)) (castN_ne K P F h10 k))

include h10 in
theorem et_one_le : ∀ k, le K P (et K P F K.one (k + 1)) (LibGeomCauchy.pw K (hv K P F) k)
  | 0 => by
    show le K P (K.mul (K.mul K.one K.one) (F.inv (castN K 1))) K.one
    rw [show K.mul (K.mul K.one K.one) (F.inv (castN K 1)) = F.inv (castN K 1) by lib_ring]
    apply inv_le K P F (LibOF.nn_castN K P 1) (castN_ne K P F h10 0)
    rw [show sub K (K.mul (castN K 1) K.one) K.one = K.zero by show sub K (K.mul (K.add K.one K.zero) K.one) K.one = _; unfold sub; lib_ring]
    exact P.nn_zero
  | k + 1 => by
    have ih := et_one_le k
    show le K P (K.mul (K.mul (et K P F K.one (k + 1)) K.one) (F.inv (castN K (k + 2))))
      (K.mul (LibGeomCauchy.pw K (hv K P F) k) (hv K P F))
    have hnn : P.nn (et K P F K.one (k + 1)) := et_one_nn K P F h10 (k + 1)
    have hi : le K P (F.inv (castN K (k + 2))) (hv K P F) := by
      apply inv_le K P F (LibOF.nn_castN K P (k + 2)) (castN_ne K P F h10 (k + 1))
      have e := hv_two K P F h10
      have t := P.nn_mul _ _ (hv_nn K P F h10) (LibOF.nn_castN K P k)
      have q : K.mul (hv K P F) (castN K k) = sub K (K.mul (castN K (k + 2)) (hv K P F)) K.one := by
        show _ = sub K (K.mul (K.add K.one (K.add K.one (castN K k))) (hv K P F)) K.one
        unfold two at e; unfold sub; lib_lc K [e] [K.neg K.one]
      rw [q] at t; exact t
    have hinv : P.nn (F.inv (castN K (k + 2))) := LibOF.nn_inv K P F _ (LibOF.nn_castN K P (k + 2)) (castN_ne K P F h10 (k + 1))
    rw [show K.mul (K.mul (et K P F K.one (k + 1)) K.one) (F.inv (castN K (k + 2)))
      = K.mul (et K P F K.one (k + 1)) (F.inv (castN K (k + 2))) by lib_ring]
    exact le_mul2 K P hnn hinv ih hi

/-- The majorant: c 0 = 1, c (k+1) = (1/2)^k. -/
def cb : Nat → R
  | 0 => K.one
  | k + 1 => LibGeomCauchy.pw K (hv K P F) k

theorem close_one_one : Close K P K.one K.one K.zero := by
  constructor
  · show P.nn (sub K K.one (sub K K.one K.zero))
    rw [show sub K K.one (sub K K.one K.zero) = K.zero by unfold sub; lib_ring]; exact P.nn_zero
  · show P.nn (sub K K.one (sub K K.zero K.one))
    rw [show sub K K.one (sub K K.zero K.one) = K.add K.one K.one by unfold sub; lib_ring]
    exact P.nn_add _ _ (LibOF.nn_one K P) (LibOF.nn_one K P)

include h10 in
theorem et_x_bound {x : R} (hx : Close K P K.one x K.zero) : ∀ k, Close K P (cb K P F k) (et K P F x k) K.zero
  | 0 => close_one_one K P
  | k + 1 => close_mono K P (et_one_le K P F h10 k)
      (LibExpUnif.et_abs K P F h10 (LibOF.nn_one K P) hx (k + 1))

include h10 in
theorem es_close {x : R} (hx : Close K P K.one x K.zero) : ∀ n, Close K P (fsum K (cb K P F) n) (es K P F x n) K.zero
  | 0 => close_refl K P P.nn_zero K.zero
  | n + 1 => by
    have c := close_add K P (es_close hx n) (et_x_bound K P F h10 hx n)
    rw [show K.add K.zero K.zero = K.zero by lib_ring] at c
    exact c

theorem fsum_cb : ∀ n, fsum K (cb K P F) (n + 1) = K.add K.one (fsum K (LibGeomCauchy.pw K (hv K P F)) n)
  | 0 => by show K.add K.zero K.one = K.add K.one K.zero; lib_ring
  | n + 1 => by
    show K.add (fsum K (cb K P F) (n + 1)) (LibGeomCauchy.pw K (hv K P F) n)
      = K.add K.one (K.add (fsum K (LibGeomCauchy.pw K (hv K P F)) n) (LibGeomCauchy.pw K (hv K P F) n))
    rw [fsum_cb n]; lib_ring

include h10 in
theorem fsum_cb_le : ∀ n, le K P (fsum K (cb K P F) n) (K.add K.one (two K))
  | 0 => by
    show P.nn (sub K (K.add K.one (two K)) K.zero)
    rw [show sub K (K.add K.one (two K)) K.zero = K.add K.one (two K) by unfold sub; lib_ring]
    exact P.nn_add _ _ (LibOF.nn_one K P) (LibGeomCauchy.nn_two K P)
  | n + 1 => by
    show P.nn (sub K (K.add K.one (two K)) (fsum K (cb K P F) (n + 1)))
    rw [fsum_cb K P F n, geom_sum_half K P F h10 n]
    rw [show sub K (K.add K.one (two K)) (K.add K.one (sub K (two K) (K.mul (two K) (LibGeomCauchy.pw K (hv K P F) n))))
      = K.mul (two K) (LibGeomCauchy.pw K (hv K P F) n) by unfold sub; lib_ring]
    exact P.nn_mul _ _ (LibGeomCauchy.nn_two K P) (LibGeomCauchy.pw_nn K P (hv_nn K P F h10) n)

include h10 in
/-- **|x| ≤ 1 ⇒ |Σ_{k<n} x^k/k!| ≤ 3.** -/
theorem es_bound {x : R} (hx : Close K P K.one x K.zero) (n : Nat) :
    Close K P (K.add K.one (two K)) (es K P F x n) K.zero :=
  close_mono K P (fsum_cb_le K P F h10 n) (es_close K P F h10 hx n)

end LibExpBound

#print axioms LibExpBound.inv_le
#print axioms LibExpBound.le_mul2
#print axioms LibExpBound.castN_ne
#print axioms LibExpBound.et_one_nn
#print axioms LibExpBound.et_one_le
#print axioms LibExpBound.close_one_one
#print axioms LibExpBound.et_x_bound
#print axioms LibExpBound.es_close
#print axioms LibExpBound.fsum_cb
#print axioms LibExpBound.fsum_cb_le
#print axioms LibExpBound.es_bound
