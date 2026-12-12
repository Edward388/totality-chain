/-
  lib/SnAddLim.lean — T46 shared library: the sine addition formula for the partial sums (with remainder)
  and for the limits, up to any e > 0 (Archimedean ordered field, 1 ≠ 0; u, v = CsSnSqCoef.u, v).
    fsum_add2               Σ (a_T + b_T) = Σ a_T + Σ b_T
    sn_add_partial          sn(x+y) m + tr (v y)(u x) m + tr (u y)(v x) m = cs x m sn y m + sn x m cs y m
    sn_add_err              |x|, |y| ≤ 1 ⇒ |sn(x+y)(2k) − (cs x sn y + sn x cs y)(2k)| ≤ 32 (1/2)^k
    sn_add_lim              sin(x+y) = sin x cos y + cos x sin y for the limits (|x|, |y| ≤ 1)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CsAddLim

namespace LibSnAddLim
open DetChain LibRing LibCS LibGron LibCauchy LibIVTRoot LibMetricTop LibSeqCont LibConvAnti LibSConvPoly
  LibSinCosSeries LibRowsTail LibTailGeom LibCsSnSqCoef LibSnAddCoef LibCsSnSqErr LibExpLimNearOne

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P) (h10 : K.one ≠ K.zero)

theorem fsum_add2 (a b : Nat → R) : ∀ m, fsum K (fun T => K.add (a T) (b T)) m = K.add (fsum K a m) (fsum K b m)
  | 0 => by show K.zero = K.add K.zero K.zero; lib_ring
  | m + 1 => by
    show K.add (fsum K (fun T => K.add (a T) (b T)) m) (K.add (a m) (b m)) = K.add (K.add (fsum K a m) (a m)) (K.add (fsum K b m) (b m))
    rw [fsum_add2 a b m]; lib_ring

include h10 in
/-- **Sine addition formula for the partial sums.** -/
theorem sn_add_partial (x y : R) (m : Nat) :
    K.add (sn K P F (K.add x y) m) (K.add (tr K (v K P F y) (u K P F x) m) (tr K (u K P F y) (v K P F x) m))
      = K.add (K.mul (cs K P F x m) (sn K P F y m)) (K.mul (sn K P F x m) (cs K P F y m)) := by
  have s := LibTailGeom.fsum_congr K (c := v K P F (K.add x y))
    (d := fun T => K.add (conv K (u K P F x) (v K P F y) T) (conv K (v K P F x) (u K P F y) T)) (sn_add_coef K P F h10 x y) m
  rw [fsum_add2 K] at s
  have a := prod_conv_tr K (u K P F x) (v K P F y) m
  have b := prod_conv_tr K (v K P F x) (u K P F y) m
  show K.add (fsum K (v K P F (K.add x y)) m) (K.add (tr K (v K P F y) (u K P F x) m) (tr K (u K P F y) (v K P F x) m))
    = K.add (K.mul (fsum K (u K P F x) m) (fsum K (v K P F y) m)) (K.mul (fsum K (v K P F x) m) (fsum K (u K P F y) m))
  rw [s, a, b]; lib_ring

/-- The error constant 32 = 2 · 16. -/
def D32 : R := K.mul (two K) (K.mul (K.mul (K.mul (two K) (two K)) (two K)) (two K))

theorem d32_nn : P.nn (D32 K) :=
  P.nn_mul _ _ (LibGeomCauchy.nn_two K P) (P.nn_mul _ _ (P.nn_mul _ _ (P.nn_mul _ _ (LibGeomCauchy.nn_two K P)
    (LibGeomCauchy.nn_two K P)) (LibGeomCauchy.nn_two K P)) (LibGeomCauchy.nn_two K P))

include h10 in
theorem sn_add_err {x y : R} (hx : Close K P K.one x K.zero) (hy : Close K P K.one y K.zero) (k : Nat) :
    Close K P (K.mul (D32 K) (LibGeomCauchy.pw K (hv K P F) k)) (sn K P F (K.add x y) (2 * k))
      (K.add (K.mul (cs K P F x (2 * k)) (sn K P F y (2 * k))) (K.mul (sn K P F x (2 * k)) (cs K P F y (2 * k)))) := by
  have c1 := close_mono K P (tr_geom_even K P F h10 (two K) (LibGeomCauchy.nn_two K P) k)
    (tr_bound K P F h10 (v K P F y) (Bm K P F) (v_close K P F h10 hy) (2 * k) (u K P F x) _ (u_close K P F h10 hx))
  have c2 := close_mono K P (tr_geom_even K P F h10 (two K) (LibGeomCauchy.nn_two K P) k)
    (tr_bound K P F h10 (u K P F y) (Bm K P F) (u_close K P F h10 hy) (2 * k) (v K P F x) _ (v_close K P F h10 hx))
  have c := close_neg K P (close_add K P c1 c2)
  have e := sn_add_partial K P F h10 x y (2 * k)
  apply close_of_sub K P
  rw [show sub K (sn K P F (K.add x y) (2 * k))
      (K.add (K.mul (cs K P F x (2 * k)) (sn K P F y (2 * k))) (K.mul (sn K P F x (2 * k)) (cs K P F y (2 * k))))
    = K.neg (K.add (tr K (v K P F y) (u K P F x) (2 * k)) (tr K (u K P F y) (v K P F x) (2 * k))) by
      unfold sub; lib_lc K [e] [K.one]]
  rw [show K.neg (K.add K.zero K.zero) = K.zero by lib_ring] at c
  rw [show K.mul (D32 K) (LibGeomCauchy.pw K (hv K P F) k)
    = K.add (K.mul (K.mul (K.mul (two K) (two K)) (two K)) (K.mul (two K) (LibGeomCauchy.pw K (hv K P F) k)))
        (K.mul (K.mul (K.mul (two K) (two K)) (two K)) (K.mul (two K) (LibGeomCauchy.pw K (hv K P F) k))) by
    unfold D32; unfold two; lib_ring]
  exact c

include h10 in
/-- **Sine addition formula** for the limits (approximate form). -/
theorem sn_add_lim (arch : ∀ x, ∃ n, le K P x (castN K n)) {x y Cx Cy Sx Sy Sxy : R}
    (hx : Close K P K.one x K.zero) (hy : Close K P K.one y K.zero)
    (hCx : SConv K P (kSp K P) (cs K P F x) Cx) (hCy : SConv K P (kSp K P) (cs K P F y) Cy)
    (hSx : SConv K P (kSp K P) (sn K P F x) Sx) (hSy : SConv K P (kSp K P) (sn K P F y) Sy)
    (hSxy : SConv K P (kSp K P) (sn K P F (K.add x y)) Sxy) :
    ∀ e, PosE K P e → Close K P e Sxy (K.add (K.mul Cx Sy) (K.mul Sx Cy)) := fun e he => by
  have hh := half_pos K P F he
  have ha := LibSConvField.sconv_sub K P F hSxy
    (LibSConvField.sconv_add K P F (LibSConvField.sconv_mul K P F h10 hCx hSy) (LibSConvField.sconv_mul K P F h10 hSx hCy))
  obtain ⟨N1, h1⟩ := ha _ hh
  obtain ⟨N2, h2⟩ := pw_small K P F h10 arch _ (d32_nn K P) hh
  have hm : N1 ≤ 2 * (N1 + N2) := Nat.le_trans (Nat.le_add_right N1 N2) (by show N1 + N2 ≤ 2 * (N1 + N2); lib_nat_le)
  have c1 := h1 _ hm
  have c2 := close_mono K P (h2 (N1 + N2) (Nat.le_add_left N2 N1)) (close_sub K P (sn_add_err K P F h10 hx hy (N1 + N2)))
  have c := close_tri K P (close_symm K P c1) c2
  rw [half_add K P F he] at c
  apply close_of_sub K P
  exact c

end LibSnAddLim

#print axioms LibSnAddLim.fsum_add2
#print axioms LibSnAddLim.sn_add_partial
#print axioms LibSnAddLim.d32_nn
#print axioms LibSnAddLim.sn_add_err
#print axioms LibSnAddLim.sn_add_lim
