/-
  lib/ExpNearOne2.lean — T46 shared library: second-order bound for the exponential partial sums near 0
  (ordered field, 1 ≠ 0).
    inv_one                 1/1 = 1
    es_split2               Σ_{k<n+2} x^k/k! = 1 + x + Σ_{k<n} x^{k+2}/(k+2)!
    inv_two_le              1/(k+1) · 1/(k+2) ≤ 1/2
    et2_close               |x| ≤ d ≤ 1 ⇒ |x^{k+2}/(k+2)!| ≤ (d²/2) c_k   (c = ExpBound.cb)
    es_near_one2            |x| ≤ d ≤ 1 ⇒ |Σ_{k<n+2} x^k/k! − (1 + x)| ≤ (3/2) d²
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ExpMulLim
import lib.CsSnCauchy

namespace LibExpNearOne2
open DetChain LibRing LibCS LibGron LibCauchy LibIVTRoot LibExpCauchy LibSConvPoly LibExpBound LibRowsTail
  LibExpMulLim LibCsSnCauchy

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P) (h10 : K.one ≠ K.zero)

include h10 in
theorem inv_one : F.inv (castN K 1) = K.one := by
  have m : K.mul (castN K 1) (F.inv (castN K 1)) = K.one := F.mul_inv _ (castN_ne K P F h10 0)
  rw [show castN K 1 = K.one from by show K.add K.one K.zero = K.one; lib_ring] at m ⊢
  lib_lc K [m] [K.one]

include h10 in
theorem es_split2 (x : R) (n : Nat) :
    es K P F x (n + 2) = K.add (K.add K.one x) (fsum K (fun k => et K P F x (k + 2)) n) := by
  rw [es_fsum K P F x (n + 2)]
  have a1 := fsum_front K (et K P F x) (n + 1)
  have a2 := fsum_front K (fun i => et K P F x (i + 1)) n
  rw [a1, a2]
  show K.add K.one (K.add (K.mul (K.mul K.one x) (F.inv (castN K 1))) (fsum K (fun k => et K P F x (k + 2)) n))
    = K.add (K.add K.one x) (fsum K (fun k => et K P F x (k + 2)) n)
  rw [inv_one K P F h10]; lib_ring

include h10 in
theorem inv_two_le (k : Nat) :
    le K P (K.mul (F.inv (castN K (k + 1))) (F.inv (castN K (k + 2)))) (K.mul K.one (hv K P F)) := by
  have e := hv_two K P F h10
  have c1 := LibOF.nn_castN K P (k + 1)
  have c2 := LibOF.nn_castN K P (k + 2)
  have l1 : le K P (F.inv (castN K (k + 1))) K.one := inv_le K P F c1 (castN_ne K P F h10 k) (by
    rw [show sub K (K.mul (castN K (k + 1)) K.one) K.one = castN K k by
      show sub K (K.mul (K.add K.one (castN K k)) K.one) K.one = castN K k; unfold sub; lib_ring]
    exact LibOF.nn_castN K P k)
  have l2 : le K P (F.inv (castN K (k + 2))) (hv K P F) := inv_le K P F c2 (castN_ne K P F h10 (k + 1)) (by
    rw [show sub K (K.mul (castN K (k + 2)) (hv K P F)) K.one = K.mul (castN K k) (hv K P F) by
      show sub K (K.mul (K.add K.one (K.add K.one (castN K k))) (hv K P F)) K.one = K.mul (castN K k) (hv K P F)
      unfold two at e; unfold sub; lib_lc K [e] [K.one]]
    exact P.nn_mul _ _ (LibOF.nn_castN K P k) (hv_nn K P F h10))
  exact le_mul2 K P (LibOF.nn_inv K P F _ c1 (castN_ne K P F h10 k)) (LibOF.nn_inv K P F _ c2 (castN_ne K P F h10 (k + 1))) l1 l2

include h10 in
theorem et2_close {x d : R} (hx : Close K P d x K.zero) (hd1 : le K P d K.one) (k : Nat) :
    Close K P (K.mul (K.mul (K.mul d d) (K.mul K.one (hv K P F))) (cb K P F k)) (et K P F x (k + 2)) K.zero := by
  have hx1 : Close K P K.one x K.zero := close_mono K P hd1 hx
  have ii := nn_close K P (P.nn_mul _ _ (LibOF.nn_inv K P F _ (LibOF.nn_castN K P (k + 1)) (castN_ne K P F h10 k))
    (LibOF.nn_inv K P F _ (LibOF.nn_castN K P (k + 2)) (castN_ne K P F h10 (k + 1)))) (inv_two_le K P F h10 k)
  have c := close_mul K P F h10 (close_mul K P F h10 hx hx) (close_mul K P F h10 (et_x_bound K P F h10 hx1 k) ii)
  rw [show K.mul (K.mul d d) (K.mul (cb K P F k) (K.mul K.one (hv K P F)))
      = K.mul (K.mul (K.mul d d) (K.mul K.one (hv K P F))) (cb K P F k) by lib_ring] at c
  show Close K P _ (K.mul (K.mul (K.mul (K.mul (et K P F x k) x) (F.inv (castN K (k + 1)))) x) (F.inv (castN K (k + 2)))) K.zero
  rw [show K.mul (K.mul (K.mul (K.mul (et K P F x k) x) (F.inv (castN K (k + 1)))) x) (F.inv (castN K (k + 2)))
    = K.mul (K.mul x x) (K.mul (et K P F x k) (K.mul (F.inv (castN K (k + 1))) (F.inv (castN K (k + 2))))) by lib_ring]
  exact c

include h10 in
/-- **Second-order bound for the exponential partial sums near 0.** -/
theorem es_near_one2 {x d : R} (hx : Close K P d x K.zero) (hd1 : le K P d K.one) (n : Nat) :
    Close K P (K.mul (K.mul (K.mul d d) (K.mul K.one (hv K P F))) (K.add K.one (two K)))
      (es K P F x (n + 2)) (K.add K.one x) := by
  have hD : P.nn (K.mul (K.mul d d) (K.mul K.one (hv K P F))) :=
    P.nn_mul _ _ (P.nn_mul _ _ (LibSinCosLip.d_nn K P F h10 hx) (LibSinCosLip.d_nn K P F h10 hx))
      (P.nn_mul _ _ (LibOF.nn_one K P) (hv_nn K P F h10))
  have s := LibSinCosSeries.fsum_close K P _ _ (fun k => et2_close K P F h10 hx hd1 k) n
  rw [LibSeriesLin.fsum_smul K _ (cb K P F) n] at s
  have s2 := close_mono K P (le_mul_left K P hD (fsum_cb_le K P F h10 n)) s
  apply close_of_sub K P
  rw [es_split2 K P F h10 x n, show sub K (K.add (K.add K.one x) (fsum K (fun k => et K P F x (k + 2)) n)) (K.add K.one x)
    = fsum K (fun k => et K P F x (k + 2)) n by unfold sub; lib_ring]
  exact s2

end LibExpNearOne2

#print axioms LibExpNearOne2.inv_one
#print axioms LibExpNearOne2.es_split2
#print axioms LibExpNearOne2.inv_two_le
#print axioms LibExpNearOne2.et2_close
#print axioms LibExpNearOne2.es_near_one2
