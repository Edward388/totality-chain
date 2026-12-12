/-
  bsd/CongruentPoints734.lean — T39 goal G844: points for congruent curves in 145601–145800 with Tunnell A = 2B
  (n = 145605, 145610, 145635, 145649, 145670, 145695, 145705, 145731, 145743, 145754, 145761), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints734
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (145605, true, 154275, 1, 20027700),
   (145610, true, 13665610, 1, 50514828000),
   (145635, false, 5357259, 11, 38856532464),
   (145649, true, 10782953281, 137, 1083132025890720),
   (145670, false, 336350, 3, 734892200),
   (145695, true, 25208095, 13, 27122718700),
   (145705, true, 5917455625, 188, 224218450321125),
   (145731, true, 17251996, 5, 70040999294),
   (145743, true, 113634213927, 733, 27758617254515160),
   (145754, false, 278516, 15, 17306626148),
   (145761, false, 52983, 1, 31256316)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 11 := rfl

end CongruentPoints734

#print axioms CongruentPoints734.on_curve
#print axioms CongruentPoints734.indep
#print axioms CongruentPoints734.count
