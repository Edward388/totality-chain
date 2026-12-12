/-
  bsd/CongruentPoints809.lean — T39 goal G857: points for congruent curves in 160601–160800 with Tunnell A = 2B
  (n = 160602, 160615, 160665, 160673, 160678, 160685, 160699, 160701, 160734, 160746, 160755, 160766, 160770, 160797), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints809
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (160602, true, 163125, 1, 11542725),
   (160615, true, 413919025, 32, 7727851005225),
   (160665, true, 298771225, 27, 4750892528300),
   (160673, true, 11645775, 7, 29284782120),
   (160678, true, 91632368, 13, 837748924440),
   (160685, true, 819315, 1, 727209000),
   (160699, false, 19481693, 27, 509875643816),
   (160701, true, 6555897, 2, 16705153989),
   (160734, true, 166341, 1, 17465805),
   (160746, true, 195248213161, 454, 85022891575227125),
   (160755, true, 32797235100, 137, 5914394084941650),
   (160766, false, 3230882, 9, 22674802688),
   (160770, true, 2497294, 3, 3216514672),
   (160797, false, 106938468, 187, 58136593140990)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 14 := rfl

end CongruentPoints809

#print axioms CongruentPoints809.on_curve
#print axioms CongruentPoints809.indep
#print axioms CongruentPoints809.count
