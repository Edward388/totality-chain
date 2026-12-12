/-
  lib/ExpMulLim.lean — T46 shared library: the exponential law g(x + y) = g(x) g(y) for the limits of the
  exponential partial sums, |x|, |y| ≤ 1, up to any e > 0 (Archimedean ordered field, 1 ≠ 0).
    es_fsum                 es x n = Σ_{k<n} et x k
    cb_le_two               c_k ≤ 2 (1/2)^k   (ExpBound.cb)
    es_mul_tr               es x n · es y n = es (x + y) n + tr (et y) (et x) n
    tr_small                |tr (et y) (et x) (2m)| ≤ 16 (1/2)^m
    exp_mul_lim             es x n → gx, es y n → gy, es (x+y) n → gxy ⇒ |gx gy − gxy| ≤ e for every e > 0
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TailGeom
import lib.ExpAddPartial
import lib.ExpBound
import lib.SConvField

namespace LibExpMulLim
open DetChain LibRing LibCS LibGron LibCauchy LibIVTRoot LibMetricTop LibSeqCont LibExpCauchy LibSConvPoly
  LibExpBound LibRowsTail LibTailGeom LibExpAddPartial

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P) (h10 : K.one ≠ K.zero)

theorem es_fsum (x : R) : ∀ n, es K P F x n = fsum K (et K P F x) n
  | 0 => rfl
  | n + 1 => by
    show K.add (es K P F x n) (et K P F x n) = K.add (fsum K (et K P F x) n) (et K P F x n)
    rw [es_fsum x n]

include h10 in
theorem cb_le_two : ∀ k, le K P (cb K P F k) (K.mul (two K) (LibGeomCauchy.pw K (hv K P F) k))
  | 0 => by
    show P.nn (sub K (K.mul (two K) K.one) K.one)
    rw [show sub K (K.mul (two K) K.one) K.one = K.one by unfold two; unfold sub; lib_ring]
    exact LibOF.nn_one K P
  | k + 1 => by
    show P.nn (sub K (K.mul (two K) (K.mul (LibGeomCauchy.pw K (hv K P F) k) (hv K P F))) (LibGeomCauchy.pw K (hv K P F) k))
    have e := hv_two K P F h10
    rw [show sub K (K.mul (two K) (K.mul (LibGeomCauchy.pw K (hv K P F) k) (hv K P F))) (LibGeomCauchy.pw K (hv K P F) k)
      = K.zero by unfold sub; lib_lc K [e] [LibGeomCauchy.pw K (hv K P F) k]]
    exact P.nn_zero

include h10 in
theorem es_mul_tr (x y : R) (n : Nat) :
    K.mul (es K P F x n) (es K P F y n) = K.add (es K P F (K.add x y) n) (tr K (et K P F y) (et K P F x) n) := by
  rw [es_fsum K P F x n, es_fsum K P F y n, es_add_conv K P F h10 x y n]
  exact prod_conv_tr K (et K P F x) (et K P F y) n

include h10 in
theorem tr_small {x y : R} (hx : Close K P K.one x K.zero) (hy : Close K P K.one y K.zero) (m : Nat) :
    Close K P (K.mul (K.mul (K.mul (two K) (two K)) (two K)) (K.mul (two K) (LibGeomCauchy.pw K (hv K P F) m)))
      (tr K (et K P F y) (et K P F x) (2 * m)) K.zero := by
  have b := tr_bound K P F h10 (et K P F y) (Bm K P F)
    (fun j => close_mono K P (cb_le_two K P F h10 j) (et_x_bound K P F h10 hy j)) (2 * m) (et K P F x)
    (fun i => K.mul (two K) (LibGeomCauchy.pw K (hv K P F) i))
    (fun i => close_mono K P (cb_le_two K P F h10 i) (et_x_bound K P F h10 hx i))
  exact close_mono K P (tr_geom_even K P F h10 (two K) (LibGeomCauchy.nn_two K P) m) b

include h10 in
/-- **Exponential law** for the limits (approximate form). -/
theorem exp_mul_lim (arch : ∀ x, ∃ n, le K P x (castN K n)) {x y gx gy gxy : R}
    (hx : Close K P K.one x K.zero) (hy : Close K P K.one y K.zero)
    (hgx : SConv K P (kSp K P) (fun n => es K P F x n) gx) (hgy : SConv K P (kSp K P) (fun n => es K P F y n) gy)
    (hgxy : SConv K P (kSp K P) (fun n => es K P F (K.add x y) n) gxy) :
    ∀ e, PosE K P e → Close K P e (K.mul gx gy) gxy := fun e he => by
  have hh := half_pos K P F he
  have hq := half_pos K P F hh
  have hp := LibSConvField.sconv_mul K P F h10 hgx hgy
  obtain ⟨N1, h1⟩ := hp _ hq
  obtain ⟨N2, h2⟩ := hgxy _ hq
  have hD : P.nn (K.mul (K.mul (K.mul (two K) (two K)) (two K)) (two K)) :=
    P.nn_mul _ _ (P.nn_mul _ _ (P.nn_mul _ _ (LibGeomCauchy.nn_two K P) (LibGeomCauchy.nn_two K P)) (LibGeomCauchy.nn_two K P))
      (LibGeomCauchy.nn_two K P)
  obtain ⟨N3, h3⟩ := pw_small K P F h10 arch _ hD hh
  let m := N1 + N2 + N3
  have hm1 : N1 ≤ 2 * m := Nat.le_trans (Nat.le_trans (Nat.le_add_right N1 N2) (Nat.le_add_right _ N3)) (by show m ≤ 2 * m; lib_nat_le)
  have hm2 : N2 ≤ 2 * m := Nat.le_trans (Nat.le_trans (Nat.le_add_left N2 N1) (Nat.le_add_right _ N3)) (by show m ≤ 2 * m; lib_nat_le)
  have c1 : Close K P (half K P F (half K P F e)) (K.mul (es K P F x (2 * m)) (es K P F y (2 * m))) (K.mul gx gy) := h1 _ hm1
  have c2 : Close K P (half K P F (half K P F e)) (es K P F (K.add x y) (2 * m)) gxy := h2 _ hm2
  have b3 := h3 m (Nat.le_add_left N3 (N1 + N2))
  have ts := close_mono K P (by
      rw [show K.mul (K.mul (K.mul (two K) (two K)) (two K)) (K.mul (two K) (LibGeomCauchy.pw K (hv K P F) m))
        = K.mul (K.mul (K.mul (K.mul (two K) (two K)) (two K)) (two K)) (LibGeomCauchy.pw K (hv K P F) m) by lib_ring]
      exact b3) (tr_small K P F h10 hx hy m)
  have cm : Close K P (half K P F e) (K.mul (es K P F x (2 * m)) (es K P F y (2 * m))) (es K P F (K.add x y) (2 * m)) := by
    apply close_of_sub K P
    rw [es_mul_tr K P F h10 x y (2 * m), show sub K (K.add (es K P F (K.add x y) (2 * m)) (tr K (et K P F y) (et K P F x) (2 * m)))
      (es K P F (K.add x y) (2 * m)) = tr K (et K P F y) (et K P F x) (2 * m) by unfold sub; lib_ring]
    exact ts
  have c := close_tri K P (close_tri K P (close_symm K P c1) cm) c2
  have a1 := half_add K P F he
  have a2 := half_add K P F hh
  rw [show K.add (K.add (half K P F (half K P F e)) (half K P F e)) (half K P F (half K P F e)) = e by
    lib_lc K [a1, a2] [K.one, K.one]] at c
  exact c

end LibExpMulLim

#print axioms LibExpMulLim.es_fsum
#print axioms LibExpMulLim.cb_le_two
#print axioms LibExpMulLim.es_mul_tr
#print axioms LibExpMulLim.tr_small
#print axioms LibExpMulLim.exp_mul_lim
