/-
  lib/SeriesLin.lean — T46 shared library: linearity of partial sums and of series limits (ordered field, 1 ≠ 0).
    fsum_add                Σ_{k<n} (a_k + b_k) = Σ a_k + Σ b_k
    fsum_smul               Σ_{k<n} c a_k = c Σ a_k
    series_add              Σ a → A, Σ b → B ⇒ Σ (a + b) → A + B
    series_smul             Σ a → A ⇒ Σ c a → c A
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.GeomSumLim

namespace LibSeriesLin
open DetChain LibRing LibCS LibGron LibCauchy LibMetricTop LibSeqCont LibSConvPoly LibGeomSumLim

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P) (h10 : K.one ≠ K.zero)

theorem fsum_add (a b : Nat → R) : ∀ n, fsum K (fun k => K.add (a k) (b k)) n = K.add (fsum K a n) (fsum K b n)
  | 0 => by show K.zero = K.add K.zero K.zero; lib_ring
  | n + 1 => by
    show K.add (fsum K (fun k => K.add (a k) (b k)) n) (K.add (a n) (b n))
      = K.add (K.add (fsum K a n) (a n)) (K.add (fsum K b n) (b n))
    rw [fsum_add a b n]; lib_ring

theorem fsum_smul (c : R) (a : Nat → R) : ∀ n, fsum K (fun k => K.mul c (a k)) n = K.mul c (fsum K a n)
  | 0 => by show K.zero = K.mul c K.zero; lib_ring
  | n + 1 => by
    show K.add (fsum K (fun k => K.mul c (a k)) n) (K.mul c (a n)) = K.mul c (K.add (fsum K a n) (a n))
    rw [fsum_smul c a n]; lib_ring

include F in
theorem series_add (a b : Nat → R) {A B : R} (ha : SConv K P (kSp K P) (fsum K a) A)
    (hb : SConv K P (kSp K P) (fsum K b) B) :
    SConv K P (kSp K P) (fsum K (fun k => K.add (a k) (b k))) (K.add A B) :=
  sconv_congr K P (fun n => (fsum_add K a b n).symm) (LibSConvField.sconv_add K P F ha hb)

include F h10 in
theorem series_smul (c : R) (a : Nat → R) {A : R} (ha : SConv K P (kSp K P) (fsum K a) A) :
    SConv K P (kSp K P) (fsum K (fun k => K.mul c (a k))) (K.mul c A) :=
  sconv_congr K P (fun n => (fsum_smul K c a n).symm) (LibSConvField.sconv_smul K P F h10 c ha)

end LibSeriesLin

#print axioms LibSeriesLin.fsum_add
#print axioms LibSeriesLin.fsum_smul
#print axioms LibSeriesLin.series_add
#print axioms LibSeriesLin.series_smul
