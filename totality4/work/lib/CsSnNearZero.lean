/-
  lib/CsSnNearZero.lean — T46 shared library: second-order bounds for the cosine and sine partial sums near 0
  (ordered field, 1 ≠ 0).
    cs_split, sn_split      cs x (n+1) = 1 + Σ_{k<n} (−1)^{k+1} x^{2k+2}/(2k+2)!,  sn x (n+1) = x + Σ_{k<n} …
    cs_near_one             |x| ≤ d ≤ 1 ⇒ |cs x (n+1) − 1| ≤ (3/2) d²
    sn_near_id              |x| ≤ d ≤ 1 ⇒ |sn x (n+1) − x| ≤ (3/2) d²
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ExpNearOne2
import lib.SinCosLip

namespace LibCsSnNearZero
open DetChain LibRing LibCS LibGron LibCauchy LibIVTRoot LibExpCauchy LibSConvPoly LibExpBound LibRowsTail
  LibLeibnizTest LibSinCosSeries LibExpNearOne2

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P) (h10 : K.one ≠ K.zero)

theorem cs_split (x : R) (n : Nat) :
    cs K P F x (n + 1) = K.add K.one (fsum K (fun k => K.mul (sgn K (k + 1)) (et K P F x (2 * k + 2))) n) := by
  have a := fsum_front K (fun k => K.mul (sgn K k) (et K P F x (2 * k))) n
  show fsum K (fun k => K.mul (sgn K k) (et K P F x (2 * k))) (n + 1) = _
  rw [a]
  show K.add (K.mul K.one K.one) (fsum K (fun k => K.mul (sgn K (k + 1)) (et K P F x (2 * k + 2))) n) = _
  lib_ring

include h10 in
theorem sn_split (x : R) (n : Nat) :
    sn K P F x (n + 1) = K.add x (fsum K (fun k => K.mul (sgn K (k + 1)) (et K P F x ((2 * k + 1) + 2))) n) := by
  have a := fsum_front K (fun k => K.mul (sgn K k) (et K P F x (2 * k + 1))) n
  show fsum K (fun k => K.mul (sgn K k) (et K P F x (2 * k + 1))) (n + 1) = _
  rw [a]
  show K.add (K.mul K.one (K.mul (K.mul K.one x) (F.inv (castN K 1))))
    (fsum K (fun k => K.mul (sgn K (k + 1)) (et K P F x ((2 * k + 1) + 2))) n) = _
  rw [inv_one K P F h10]; lib_ring

include h10 in
theorem sum_bound {x d : R} (hx : Close K P d x K.zero) (hd1 : le K P d K.one) (f : Nat → Nat)
    (hf : ∀ n, le K P (fsum K (fun k => cb K P F (f k)) n) (fsum K (cb K P F) (2 * n))) (n : Nat) :
    Close K P (K.mul (K.mul (K.mul d d) (K.mul K.one (hv K P F))) (K.add K.one (two K)))
      (fsum K (fun k => K.mul (sgn K (k + 1)) (et K P F x (f k + 2))) n) K.zero := by
  have hdn := LibSinCosLip.d_nn K P F h10 hx
  have hD : P.nn (K.mul (K.mul d d) (K.mul K.one (hv K P F))) :=
    P.nn_mul _ _ (P.nn_mul _ _ hdn hdn) (P.nn_mul _ _ (LibOF.nn_one K P) (hv_nn K P F h10))
  have s := LibSinCosSeries.fsum_close K P _ (fun k => K.mul (K.mul (K.mul d d) (K.mul K.one (hv K P F))) (cb K P F (f k)))
    (fun k => sgn_close K P (et2_close K P F h10 hx hd1 (f k)) (k + 1)) n
  rw [LibSeriesLin.fsum_smul K _ (fun k => cb K P F (f k)) n] at s
  exact close_mono K P (le_mul_left K P hD (le_trans K P (hf n) (fsum_cb_le K P F h10 (2 * n)))) s

include h10 in
/-- **Second-order bound for the cosine partial sums near 0.** -/
theorem cs_near_one {x d : R} (hx : Close K P d x K.zero) (hd1 : le K P d K.one) (n : Nat) :
    Close K P (K.mul (K.mul (K.mul d d) (K.mul K.one (hv K P F))) (K.add K.one (two K))) (cs K P F x (n + 1)) K.one := by
  apply close_of_sub K P
  rw [cs_split K P F x n, show sub K (K.add K.one (fsum K (fun k => K.mul (sgn K (k + 1)) (et K P F x (2 * k + 2))) n)) K.one
    = fsum K (fun k => K.mul (sgn K (k + 1)) (et K P F x (2 * k + 2))) n by unfold sub; lib_ring]
  exact sum_bound K P F h10 hx hd1 (fun k => 2 * k) (fun n => (fsum_even_le K P (cb K P F) (cb_nn K P F h10) n).1) n

include h10 in
/-- **Second-order bound for the sine partial sums near 0.** -/
theorem sn_near_id {x d : R} (hx : Close K P d x K.zero) (hd1 : le K P d K.one) (n : Nat) :
    Close K P (K.mul (K.mul (K.mul d d) (K.mul K.one (hv K P F))) (K.add K.one (two K))) (sn K P F x (n + 1)) x := by
  apply close_of_sub K P
  rw [sn_split K P F h10 x n, show sub K (K.add x (fsum K (fun k => K.mul (sgn K (k + 1)) (et K P F x ((2 * k + 1) + 2))) n)) x
    = fsum K (fun k => K.mul (sgn K (k + 1)) (et K P F x ((2 * k + 1) + 2))) n by unfold sub; lib_ring]
  exact sum_bound K P F h10 hx hd1 (fun k => 2 * k + 1) (fun n => (fsum_even_le K P (cb K P F) (cb_nn K P F h10) n).2) n

end LibCsSnNearZero

#print axioms LibCsSnNearZero.cs_split
#print axioms LibCsSnNearZero.sn_split
#print axioms LibCsSnNearZero.sum_bound
#print axioms LibCsSnNearZero.cs_near_one
#print axioms LibCsSnNearZero.sn_near_id
