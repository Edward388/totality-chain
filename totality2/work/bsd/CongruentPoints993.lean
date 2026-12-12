/-
  bsd/CongruentPoints993.lean — T39 goal G884: points for congruent curves in 197401–197600 with Tunnell A = 2B
  (n = 197403, 197439, 197445, 197455, 197465, 197491, 197526, 197535, 197538, 197554, 197565, 197566), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints993
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (197403, true, 251451099601, 110, 126084213504916849),
   (197439, true, 198400, 1, 8687440),
   (197445, false, 163805, 1, 44616500),
   (197455, true, 116645032854289, 10138, 1240580020425232728687),
   (197465, false, 47961, 1, 41949888),
   (197491, true, 371805813, 1, 7169257873212),
   (197526, true, 59776458, 17, 137117674512),
   (197535, true, 10540102225, 227, 280900369801700),
   (197538, false, 164738, 1, 44243920),
   (197554, true, 3171961, 4, 472134195),
   (197565, false, 786615, 2, 67240125),
   (197566, true, 112810186, 11, 1170969730680)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 12 := rfl

end CongruentPoints993

#print axioms CongruentPoints993.on_curve
#print axioms CongruentPoints993.indep
#print axioms CongruentPoints993.count
