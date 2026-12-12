/-
  lib/EtBound2.lean — T46 shared library: on |x| ≤ 2 the exponential terms are bounded by 16 (1/2)^k
  (ordered field, 1 ≠ 0; h = 1/2, S16 = 2·2·2·2).
    inv4_le                 1/(k+4) ≤ h²
    et2_three               2³/3! ≤ 2
    et2_tail                2^{k+3}/(k+3)! ≤ (2³/3!) h^k
    et2_le                  2^k/k! ≤ 16 h^k
    et_bound2               |x| ≤ 2 ⇒ |x^k/k!| ≤ 16 h^k
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CsAlt2
import lib.ExpUnif

namespace LibEtBound2
open DetChain LibRing LibCS LibGron LibCauchy LibIVTRoot LibExpCauchy LibSConvPoly LibExpBound LibExpNearOne2
  LibCsNearFourth LibSnNearThird

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P) (h10 : K.one ≠ K.zero)

def S16 : R := K.mul (K.mul (two K) (two K)) (K.mul (two K) (two K))

include h10 in
theorem inv4_le (k : Nat) : le K P (F.inv (castN K (k + 4))) (K.mul (hv K P F) (hv K P F)) := by
  have e := hv_two K P F h10
  exact inv_le K P F (LibOF.nn_castN K P (k + 4)) (castN_ne K P F h10 (k + 3)) (by
    rw [show sub K (K.mul (castN K (k + 4)) (K.mul (hv K P F) (hv K P F))) K.one
        = K.mul (castN K k) (K.mul (hv K P F) (hv K P F)) by
      show sub K (K.mul (K.add K.one (K.add K.one (K.add K.one (K.add K.one (castN K k))))) (K.mul (hv K P F) (hv K P F))) K.one = _
      unfold two at e; unfold sub; lib_lc K [e] [K.add (K.mul (K.add K.one K.one) (hv K P F)) K.one]]
    exact P.nn_mul _ _ (LibOF.nn_castN K P k) (P.nn_mul _ _ (hv_nn K P F h10) (hv_nn K P F h10)))

include h10 in
theorem et2_three : le K P (et K P F (two K) 3) (two K) := by
  have n2 := LibGeomCauchy.nn_two K P
  have t : le K P (K.mul (K.mul (K.mul (two K) (two K)) (two K)) (K.mul (K.mul (F.inv (castN K 1)) (F.inv (castN K 2))) (F.inv (castN K 3))))
      (K.mul (K.mul (K.mul (two K) (two K)) (two K)) (K.mul (K.mul K.one (hv K P F)) (hv K P F))) :=
    le_mul_left K P (P.nn_mul _ _ (P.nn_mul _ _ n2 n2) n2) (inv_three_le K P F h10 0)
  have e := hv_two K P F h10
  rw [show K.mul (K.mul (K.mul (two K) (two K)) (two K)) (K.mul (K.mul K.one (hv K P F)) (hv K P F)) = two K by
    lib_lc K [e] [K.mul (K.add (K.mul (two K) (hv K P F)) K.one) (two K)]] at t
  show le K P (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul K.one (two K)) (F.inv (castN K 1))) (two K)) (F.inv (castN K 2))) (two K))
    (F.inv (castN K 3))) _
  rw [show K.mul (K.mul (K.mul (K.mul (K.mul (K.mul K.one (two K)) (F.inv (castN K 1))) (two K)) (F.inv (castN K 2))) (two K))
      (F.inv (castN K 3))
    = K.mul (K.mul (K.mul (two K) (two K)) (two K)) (K.mul (K.mul (F.inv (castN K 1)) (F.inv (castN K 2))) (F.inv (castN K 3))) by
    lib_ring]
  exact t

include h10 in
theorem et2_tail : ∀ k, le K P (et K P F (two K) (k + 3)) (K.mul (et K P F (two K) 3) (LibGeomCauchy.pw K (hv K P F) k))
  | 0 => by
    show P.nn (sub K (K.mul (et K P F (two K) 3) K.one) (et K P F (two K) 3))
    rw [show sub K (K.mul (et K P F (two K) 3) K.one) (et K P F (two K) 3) = K.zero by unfold sub; lib_ring]
    exact P.nn_zero
  | k + 1 => by
    have n2 := LibGeomCauchy.nn_two K P
    have ih := et2_tail k
    have t := le_mul2 K P (LibExpMono.et_nn K P F h10 n2 (k + 3))
      (P.nn_mul _ _ n2 (LibOF.nn_inv K P F _ (LibOF.nn_castN K P (k + 4)) (castN_ne K P F h10 (k + 3)))) ih
      (le_mul_left K P n2 (inv4_le K P F h10 k))
    have e := hv_two K P F h10
    show le K P (K.mul (K.mul (et K P F (two K) (k + 3)) (two K)) (F.inv (castN K (k + 4))))
      (K.mul (et K P F (two K) 3) (K.mul (LibGeomCauchy.pw K (hv K P F) k) (hv K P F)))
    rw [show K.mul (K.mul (et K P F (two K) (k + 3)) (two K)) (F.inv (castN K (k + 4)))
        = K.mul (et K P F (two K) (k + 3)) (K.mul (two K) (F.inv (castN K (k + 4)))) by lib_ring,
      show K.mul (et K P F (two K) 3) (K.mul (LibGeomCauchy.pw K (hv K P F) k) (hv K P F))
        = K.mul (K.mul (et K P F (two K) 3) (LibGeomCauchy.pw K (hv K P F) k)) (K.mul (two K) (K.mul (hv K P F) (hv K P F))) by
        lib_lc K [e] [K.neg (K.mul (K.mul (et K P F (two K) 3) (LibGeomCauchy.pw K (hv K P F) k)) (hv K P F))]]
    exact t

include h10 in
theorem et2_le : ∀ k, le K P (et K P F (two K) k) (K.mul (S16 K) (LibGeomCauchy.pw K (hv K P F) k))
  | 0 => by
    show P.nn (sub K (K.mul (S16 K) K.one) K.one)
    rw [show sub K (K.mul (S16 K) K.one) K.one
      = K.add (K.add K.one (two K)) (K.add (K.mul (two K) (two K)) (K.mul (K.mul (two K) (two K)) (two K))) by
      unfold S16 two; unfold sub; lib_ring]
    have n2 := LibGeomCauchy.nn_two K P
    exact P.nn_add _ _ (P.nn_add _ _ (LibOF.nn_one K P) n2) (P.nn_add _ _ (P.nn_mul _ _ n2 n2) (P.nn_mul _ _ (P.nn_mul _ _ n2 n2) n2))
  | 1 => by
    have e := hv_two K P F h10
    show P.nn (sub K (K.mul (S16 K) (K.mul K.one (hv K P F))) (K.mul (K.mul K.one (two K)) (F.inv (castN K 1))))
    rw [inv_one K P F h10, show sub K (K.mul (S16 K) (K.mul K.one (hv K P F))) (K.mul (K.mul K.one (two K)) K.one)
      = K.add (two K) (K.add (two K) (two K)) by
      unfold S16 two at *; unfold sub; lib_lc K [e] [(K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add (K.add K.one K.one) (K.add K.one K.one)))]]
    have n2 := LibGeomCauchy.nn_two K P
    exact P.nn_add _ _ n2 (P.nn_add _ _ n2 n2)
  | 2 => by
    have e := hv_two K P F h10
    show P.nn (sub K (K.mul (S16 K) (K.mul (K.mul K.one (hv K P F)) (hv K P F)))
      (K.mul (K.mul (K.mul (K.mul K.one (two K)) (F.inv (castN K 1))) (two K)) (F.inv (castN K 2))))
    rw [inv_one K P F h10, inv_castN_two K P F, show sub K (K.mul (S16 K) (K.mul (K.mul K.one (hv K P F)) (hv K P F)))
      (K.mul (K.mul (K.mul (K.mul K.one (two K)) K.one) (two K)) (hv K P F)) = two K by
      unfold S16 two at *; unfold sub
      lib_lc K [e] [K.add (K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add (K.add K.one K.one) (K.add K.one K.one))) (hv K P F)) (K.add K.one K.one)]]
    exact LibGeomCauchy.nn_two K P
  | k + 3 => by
    have e := hv_two K P F h10
    have u := le_mul_left K P (LibGeomCauchy.pw_nn K P (hv_nn K P F h10) k) (et2_three K P F h10)
    rw [show K.mul (LibGeomCauchy.pw K (hv K P F) k) (et K P F (two K) 3) = K.mul (et K P F (two K) 3) (LibGeomCauchy.pw K (hv K P F) k) by
      lib_ring] at u
    have t := le_trans K P (et2_tail K P F h10 k) u
    rw [show K.mul (LibGeomCauchy.pw K (hv K P F) k) (two K) = K.mul (S16 K) (LibGeomCauchy.pw K (hv K P F) (k + 3)) by
      show _ = K.mul (S16 K) (K.mul (K.mul (K.mul (LibGeomCauchy.pw K (hv K P F) k) (hv K P F)) (hv K P F)) (hv K P F))
      unfold S16
      lib_lc K [e] [K.neg (K.mul (LibGeomCauchy.pw K (hv K P F) k) (K.add (K.mul (K.mul (K.mul (two K) (two K)) (two K)) (K.mul (hv K P F) (hv K P F)))
        (K.add (K.mul (K.mul (two K) (two K)) (hv K P F)) (two K))))]] at t
    exact t

include h10 in
/-- **|x^k/k!| ≤ 16 (1/2)^k on |x| ≤ 2.** -/
theorem et_bound2 {x : R} (hx : Close K P (two K) x K.zero) (k : Nat) :
    Close K P (K.mul (S16 K) (LibGeomCauchy.pw K (hv K P F) k)) (et K P F x k) K.zero :=
  close_mono K P (et2_le K P F h10 k) (LibExpUnif.et_abs K P F h10 (LibGeomCauchy.nn_two K P) hx k)

end LibEtBound2

#print axioms LibEtBound2.inv4_le
#print axioms LibEtBound2.et2_three
#print axioms LibEtBound2.et2_tail
#print axioms LibEtBound2.et2_le
#print axioms LibEtBound2.et_bound2
