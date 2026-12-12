/-
  lib/CsSnDouble.lean — T46 shared library: the double-angle formulas for the cosine and sine limits,
  |x| ≤ 1, up to any e > 0 (Archimedean ordered field, 1 ≠ 0).
    cs_double               cs (2x) n → C2 ⇒ |C2 − (C² − S²)| ≤ e
    sn_double               sn (2x) n → S2 ⇒ |S2 − 2 S C| ≤ e
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SnAddLim
import lib.ExpLimSq

namespace LibCsSnDouble
open DetChain LibRing LibCS LibGron LibCauchy LibMetricTop LibSeqCont LibSinCosSeries LibCsAddLim LibSnAddLim LibExpLimSq

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P) (h10 : K.one ≠ K.zero)

include h10 in
/-- **cos 2x = cos² x − sin² x** for the limits. -/
theorem cs_double (arch : ∀ x, ∃ n, le K P x (castN K n)) {x C S C2 : R} (hx : Close K P K.one x K.zero)
    (hC : SConv K P (kSp K P) (cs K P F x) C) (hS : SConv K P (kSp K P) (sn K P F x) S)
    (hC2 : SConv K P (kSp K P) (cs K P F (K.mul (two K) x)) C2) :
    ∀ e, PosE K P e → Close K P e C2 (K.add (K.mul C C) (K.neg (K.mul S S))) := by
  rw [two_mul_eq K x] at hC2
  exact cs_add_lim K P F h10 arch hx hx hC hC hS hS hC2

include h10 in
/-- **sin 2x = 2 sin x cos x** for the limits. -/
theorem sn_double (arch : ∀ x, ∃ n, le K P x (castN K n)) {x C S S2 : R} (hx : Close K P K.one x K.zero)
    (hC : SConv K P (kSp K P) (cs K P F x) C) (hS : SConv K P (kSp K P) (sn K P F x) S)
    (hS2 : SConv K P (kSp K P) (sn K P F (K.mul (two K) x)) S2) :
    ∀ e, PosE K P e → Close K P e S2 (K.mul (two K) (K.mul S C)) := by
  rw [two_mul_eq K x] at hS2
  intro e he
  have t := sn_add_lim K P F h10 arch hx hx hC hC hS hS hS2 e he
  rw [show K.add (K.mul C S) (K.mul S C) = K.mul (two K) (K.mul S C) by unfold two; lib_ring] at t
  exact t

end LibCsSnDouble

#print axioms LibCsSnDouble.cs_double
#print axioms LibCsSnDouble.sn_double
