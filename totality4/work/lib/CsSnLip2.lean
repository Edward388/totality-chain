/-
  lib/CsSnLip2.lean — T46 shared library: the cosine and sine partial sums are 32-Lipschitz on |x| ≤ 2
  (ordered field, 1 ≠ 0; S16 = 16, h = 1/2).
    et_diff2                |x|, |y| ≤ 2, |x − y| ≤ d ⇒ |x^{k+1}/(k+1)! − y^{k+1}/(k+1)!| ≤ d 2^k/k!
    et_diff2_geom           … ≤ d · 16 h^k
    cs_lip2, sn_lip2        |cs x n − cs y n|, |sn x n − sn y n| ≤ d · 16 · 2
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CsSnCauchy2
import lib.SinCosLip
import lib.GeomSumLim

namespace LibCsSnLip2
open DetChain LibRing LibCS LibGron LibCauchy LibIVTRoot LibExpCauchy LibSConvPoly LibExpBound LibLeibnizTest
  LibSinCosSeries LibCsSnCauchy LibEtBound2 LibCsSnCauchy2 LibExpNearOne2 LibCsSnNearZero LibSinCosLip

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P) (h10 : K.one ≠ K.zero)

include h10 in
theorem et_diff2 {x y d : R} (hx : Close K P (two K) x K.zero) (hy : Close K P (two K) y K.zero) (hd : Close K P d x y) :
    ∀ k, Close K P (K.mul d (et K P F (two K) k)) (et K P F x (k + 1)) (et K P F y (k + 1))
  | 0 => by
    apply close_of_sub K P
    show Close K P _ (sub K (K.mul (K.mul K.one x) (F.inv (castN K 1))) (K.mul (K.mul K.one y) (F.inv (castN K 1)))) K.zero
    rw [inv_one K P F h10, show sub K (K.mul (K.mul K.one x) K.one) (K.mul (K.mul K.one y) K.one) = sub K x y by unfold sub; lib_ring,
      show K.mul d (et K P F (two K) 0) = d by show K.mul d K.one = d; lib_ring]
    exact close_sub K P hd
  | k + 1 => by
    have ih := et_diff2 hx hy hd k
    have i2n := LibOF.nn_inv K P F _ (LibOF.nn_castN K P (k + 2)) (castN_ne K P F h10 (k + 1))
    have ci : Close K P (F.inv (castN K (k + 2))) (F.inv (castN K (k + 2))) K.zero := nn_close K P i2n (by
      show P.nn (sub K (F.inv (castN K (k + 2))) (F.inv (castN K (k + 2))))
      rw [show sub K (F.inv (castN K (k + 2))) (F.inv (castN K (k + 2))) = K.zero by unfold sub; lib_ring]; exact P.nn_zero)
    have c1 := close_mul K P F h10 (close_sub K P ih) hx
    have c2 := close_mul K P F h10 (LibExpUnif.et_abs K P F h10 (LibGeomCauchy.nn_two K P) hy (k + 1)) (close_sub K P hd)
    have c12 := close_add K P c1 c2
    rw [show K.add K.zero K.zero = K.zero by lib_ring] at c12
    have c := close_mul K P F h10 c12 ci
    have m1 : K.mul (castN K (k + 1)) (F.inv (castN K (k + 1))) = K.one := F.mul_inv _ (castN_ne K P F h10 k)
    have m2 : K.mul (K.add K.one (castN K (k + 1))) (F.inv (castN K (k + 2))) = K.one := F.mul_inv _ (castN_ne K P F h10 (k + 1))
    apply close_of_sub K P
    show Close K P (K.mul d (K.mul (K.mul (et K P F (two K) k) (two K)) (F.inv (castN K (k + 1)))))
      (sub K (K.mul (K.mul (et K P F x (k + 1)) x) (F.inv (castN K (k + 2))))
        (K.mul (K.mul (et K P F y (k + 1)) y) (F.inv (castN K (k + 2))))) K.zero
    rw [show sub K (K.mul (K.mul (et K P F x (k + 1)) x) (F.inv (castN K (k + 2))))
        (K.mul (K.mul (et K P F y (k + 1)) y) (F.inv (castN K (k + 2))))
      = K.mul (K.add (K.mul (sub K (et K P F x (k + 1)) (et K P F y (k + 1))) x) (K.mul (et K P F y (k + 1)) (sub K x y)))
          (F.inv (castN K (k + 2))) by unfold sub; lib_ring]
    have q : K.mul (K.add (K.mul (K.mul d (et K P F (two K) k)) (two K))
        (K.mul (K.mul (K.mul (et K P F (two K) k) (two K)) (F.inv (castN K (k + 1)))) d)) (F.inv (castN K (k + 2)))
      = K.mul d (K.mul (K.mul (et K P F (two K) k) (two K)) (F.inv (castN K (k + 1)))) := by
      lib_lc K [m1, m2] [K.neg (K.mul (K.mul (K.mul d (et K P F (two K) k)) (two K)) (F.inv (castN K (k + 2)))),
        K.mul (K.mul (K.mul d (et K P F (two K) k)) (two K)) (F.inv (castN K (k + 1)))]
    rw [← q]
    exact c

include h10 in
theorem et_diff2_geom {x y d : R} (hx : Close K P (two K) x K.zero) (hy : Close K P (two K) y K.zero) (hd : Close K P d x y)
    (k j : Nat) :
    Close K P (K.mul (K.mul d (S16 K)) (LibGeomCauchy.pw K (hv K P F) k)) (et K P F x (k + j + 1)) (et K P F y (k + j + 1)) := by
  have t := le_mul_left K P (d_nn K P F h10 hd)
    (le_trans K P (et2_le K P F h10 (k + j)) (le_mul_left K P (s16_nn K P) (pw_shift_le K P F h10 k j)))
  rw [show K.mul d (K.mul (S16 K) (LibGeomCauchy.pw K (hv K P F) k)) = K.mul (K.mul d (S16 K)) (LibGeomCauchy.pw K (hv K P F) k) by
    lib_ring] at t
  exact close_mono K P t (et_diff2 K P F h10 hx hy hd (k + j))

theorem fsum_le_mono (a b : Nat → R) (h : ∀ k, le K P (a k) (b k)) : ∀ n, le K P (fsum K a n) (fsum K b n)
  | 0 => by show P.nn (sub K K.zero K.zero); rw [show sub K K.zero K.zero = K.zero by unfold sub; lib_ring]; exact P.nn_zero
  | n + 1 => le_add2 K P (fsum_le_mono a b h n) (h n)

include h10 in
theorem geom_d_le {d : R} (hdn : P.nn d) (n : Nat) :
    le K P (fsum K (fun k => K.mul (K.mul d (S16 K)) (LibGeomCauchy.pw K (hv K P F) k)) n) (K.mul (K.mul d (S16 K)) (two K)) := by
  rw [LibSeriesLin.fsum_smul K _ _ n, LibGeomSumLim.geom_sum_half K P F h10 n]
  show P.nn (sub K _ _)
  rw [show sub K (K.mul (K.mul d (S16 K)) (two K)) (K.mul (K.mul d (S16 K)) (sub K (two K) (K.mul (two K) (LibGeomCauchy.pw K (hv K P F) n))))
    = K.mul (K.mul d (S16 K)) (K.mul (two K) (LibGeomCauchy.pw K (hv K P F) n)) by unfold sub; lib_ring]
  exact P.nn_mul _ _ (P.nn_mul _ _ hdn (s16_nn K P)) (P.nn_mul _ _ (LibGeomCauchy.nn_two K P) (LibGeomCauchy.pw_nn K P (hv_nn K P F h10) n))

include h10 in
theorem sum_close {x y d : R} (hx : Close K P (two K) x K.zero) (hy : Close K P (two K) y K.zero) (hd : Close K P d x y)
    (g m : Nat → Nat) (hm : ∀ k, m k = k + g k + 1) (s : Nat → Nat) (n : Nat) :
    Close K P (K.mul (K.mul d (S16 K)) (two K))
      (fsum K (fun k => K.mul (sgn K (s k)) (et K P F x (m k))) n)
      (fsum K (fun k => K.mul (sgn K (s k)) (et K P F y (m k))) n) :=
  close_mono K P (geom_d_le K P F h10 (d_nn K P F h10 hd) n)
    (fsum_diff_close K P _ _ _ (fun k => by
      apply close_of_sub K P
      rw [sgn_diff K]
      have t := et_diff2_geom K P F h10 hx hy hd k (g k)
      rw [← hm k] at t
      exact sgn_close K P (close_sub K P t) (s k)) n)

include h10 in
/-- **The cosine partial sums are 32-Lipschitz on |x| ≤ 2.** -/
theorem cs_lip2 {x y d : R} (hx : Close K P (two K) x K.zero) (hy : Close K P (two K) y K.zero) (hd : Close K P d x y) :
    ∀ n, Close K P (K.mul (K.mul d (S16 K)) (two K)) (cs K P F x n) (cs K P F y n)
  | 0 => close_refl K P (P.nn_mul _ _ (P.nn_mul _ _ (d_nn K P F h10 hd) (s16_nn K P)) (LibGeomCauchy.nn_two K P)) K.zero
  | n + 1 => by
    rw [cs_split K P F x n, cs_split K P F y n]
    have c := close_add K P (close_refl K P P.nn_zero K.one) (sum_close K P F h10 hx hy hd (fun k => k + 1) (fun k => 2 * k + 2) (fun k => by show 2 * k + 2 = k + (k + 1) + 1; lib_nat) (fun k => k + 1) n)
    rw [show K.add K.zero (K.mul (K.mul d (S16 K)) (two K)) = K.mul (K.mul d (S16 K)) (two K) by lib_ring] at c
    exact c

include h10 in
/-- **The sine partial sums are 32-Lipschitz on |x| ≤ 2.** -/
theorem sn_lip2 {x y d : R} (hx : Close K P (two K) x K.zero) (hy : Close K P (two K) y K.zero) (hd : Close K P d x y)
    (n : Nat) : Close K P (K.mul (K.mul d (S16 K)) (two K)) (sn K P F x n) (sn K P F y n) :=
  sum_close K P F h10 hx hy hd (fun k => k) (fun k => 2 * k + 1) (fun k => by show 2 * k + 1 = k + k + 1; lib_nat) (fun k => k) n

end LibCsSnLip2

#print axioms LibCsSnLip2.et_diff2
#print axioms LibCsSnLip2.et_diff2_geom
#print axioms LibCsSnLip2.fsum_le_mono
#print axioms LibCsSnLip2.geom_d_le
#print axioms LibCsSnLip2.sum_close
#print axioms LibCsSnLip2.cs_lip2
#print axioms LibCsSnLip2.sn_lip2
