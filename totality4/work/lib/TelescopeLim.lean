/-
  lib/TelescopeLim.lean — T46 shared library: telescoping series (ordered field).
    fsum_tel                Σ_{k<n} (b_{k+1} − b_k) = b_n − b_0
    series_tel              b_n → L ⇒ Σ_{k<n} (b_{k+1} − b_k) → L − b_0
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.GeomSumLim

namespace LibTelescopeLim
open DetChain LibRing LibCS LibGron LibCauchy LibMetricTop LibSeqCont LibSConvPoly LibGeomSumLim

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P)

theorem fsum_tel (b : Nat → R) : ∀ n, fsum K (fun k => sub K (b (k + 1)) (b k)) n = sub K (b n) (b 0)
  | 0 => by show K.zero = sub K (b 0) (b 0); unfold sub; lib_ring
  | n + 1 => by
    show K.add (fsum K (fun k => sub K (b (k + 1)) (b k)) n) (sub K (b (n + 1)) (b n)) = sub K (b (n + 1)) (b 0)
    rw [fsum_tel b n]; unfold sub; lib_ring

include F in
/-- **Telescoping series.** -/
theorem series_tel (b : Nat → R) {L : R} (hb : SConv K P (kSp K P) b L) :
    SConv K P (kSp K P) (fsum K (fun k => sub K (b (k + 1)) (b k))) (sub K L (b 0)) :=
  sconv_congr K P (fun n => (fsum_tel K b n).symm)
    (LibSConvField.sconv_sub K P F hb (sconv_const K P (kSp K P) (b 0)))

end LibTelescopeLim

#print axioms LibTelescopeLim.fsum_tel
#print axioms LibTelescopeLim.series_tel
