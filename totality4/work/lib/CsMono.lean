/-
  lib/CsMono.lean — T46 shared library: the cosine is decreasing on [0, 1]
  (ordered field, 1 ≠ 0). With D_m = x^m/m! − y^m/m! (SnMono):
    fsum_neg_sgn            Σ (−(−1)^k) a_k = −Σ (−1)^k a_k
    cs_diff_alt             cs y (n+1) − cs x (n+1) = Σ_{k<n} (−1)^k D_{2k+2}
    cs_mono_partial         0 ≤ y ≤ x ≤ 1 ⇒ cs x n ≤ cs y n
    cs_lim_mono             cs x n → Cx, cs y n → Cy ⇒ Cx ≤ Cy + e
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SnMono

namespace LibCsMono
open DetChain LibRing LibCS LibGron LibCauchy LibIVTRoot LibMetricTop LibSeqCont LibExpCauchy LibSConvPoly LibExpBound
  LibLeibnizTest LibSinCosSeries LibCsSnNearZero LibSnMono

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P) (h10 : K.one ≠ K.zero)

theorem fsum_neg_sgn (a : Nat → R) : ∀ n,
    fsum K (fun k => K.mul (sgn K (k + 1)) (a k)) n = K.neg (fsum K (fun k => K.mul (sgn K k) (a k)) n)
  | 0 => by show K.zero = K.neg K.zero; lib_ring
  | n + 1 => by
    show K.add (fsum K (fun k => K.mul (sgn K (k + 1)) (a k)) n) (K.mul (K.neg (sgn K n)) (a n))
      = K.neg (K.add (fsum K (fun k => K.mul (sgn K k) (a k)) n) (K.mul (sgn K n) (a n)))
    rw [fsum_neg_sgn a n]; lib_ring

theorem cs_diff_alt (x y : R) (n : Nat) :
    sub K (cs K P F y (n + 1)) (cs K P F x (n + 1))
      = alt K (fun k => sub K (et K P F x (2 * k + 2)) (et K P F y (2 * k + 2))) n := by
  rw [cs_split K P F y n, cs_split K P F x n, fsum_neg_sgn K (fun k => et K P F y (2 * k + 2)) n,
    fsum_neg_sgn K (fun k => et K P F x (2 * k + 2)) n]
  show _ = fsum K (fun k => K.mul (sgn K k) (sub K (et K P F x (2 * k + 2)) (et K P F y (2 * k + 2)))) n
  rw [fsum_sgn_sub K (fun k => et K P F x (2 * k + 2)) (fun k => et K P F y (2 * k + 2)) n]
  unfold sub; lib_ring

include h10 in
theorem cs_mono_partial_succ {x y : R} (hy0 : P.nn y) (hyx : le K P y x) (hx1 : le K P x K.one) (n : Nat) :
    le K P (cs K P F x (n + 1)) (cs K P F y (n + 1)) := by
  have tb := tail_bound K P (fun k => sub K (et K P F x (2 * k + 2)) (et K P F y (2 * k + 2)))
    (fun k => diff_nn K P F h10 hy0 hyx (2 * k + 1)) (fun k => diff_dec K P F h10 hy0 hyx hx1 (2 * k + 1)) n 0
  have hs := alt_shift K (fun k => sub K (et K P F x (2 * k + 2)) (et K P F y (2 * k + 2))) n 0
  rw [Nat.zero_add] at hs
  show P.nn (sub K (cs K P F y (n + 1)) (cs K P F x (n + 1)))
  rw [cs_diff_alt K P F x y n, hs]
  show P.nn (K.add K.zero (K.mul K.one (tail K (fun k => sub K (et K P F x (2 * k + 2)) (et K P F y (2 * k + 2))) 0 n)))
  rw [show K.add K.zero (K.mul K.one (tail K (fun k => sub K (et K P F x (2 * k + 2)) (et K P F y (2 * k + 2))) 0 n))
    = tail K (fun k => sub K (et K P F x (2 * k + 2)) (et K P F y (2 * k + 2))) 0 n by lib_ring]
  exact tb.1

include h10 in
/-- **The cosine partial sums are decreasing on [0, 1].** -/
theorem cs_mono_partial {x y : R} (hy0 : P.nn y) (hyx : le K P y x) (hx1 : le K P x K.one) :
    ∀ n, le K P (cs K P F x n) (cs K P F y n)
  | 0 => by show P.nn (sub K K.zero K.zero); rw [show sub K K.zero K.zero = K.zero by unfold sub; lib_ring]; exact P.nn_zero
  | n + 1 => cs_mono_partial_succ K P F h10 hy0 hyx hx1 n

include h10 in
/-- **The cosine limit is decreasing on [0, 1]** (up to e). -/
theorem cs_lim_mono {x y Cx Cy : R} (hy0 : P.nn y) (hyx : le K P y x) (hx1 : le K P x K.one)
    (hCx : SConv K P (kSp K P) (cs K P F x) Cx) (hCy : SConv K P (kSp K P) (cs K P F y) Cy) :
    ∀ e, PosE K P e → le K P Cx (K.add Cy e) :=
  LibEsMonoPos.lim_le K P F (fun n => cs_mono_partial K P F h10 hy0 hyx hx1 n) hCx hCy

end LibCsMono

#print axioms LibCsMono.fsum_neg_sgn
#print axioms LibCsMono.cs_diff_alt
#print axioms LibCsMono.cs_mono_partial_succ
#print axioms LibCsMono.cs_mono_partial
#print axioms LibCsMono.cs_lim_mono
