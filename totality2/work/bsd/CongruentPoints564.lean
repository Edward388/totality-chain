/-
  bsd/CongruentPoints564.lean — T39 goal G782: points for congruent curves in 111601–111800 with Tunnell A = 2B
  (n = 111605, 111670, 111673, 111685, 111695, 111718, 111754, 111755, 111765), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints564
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (111605, true, 153621, 1, 41375256),
   (111670, false, 2627681859, 317, 559236998607639),
   (111673, true, 21576025, 1, 100219293720),
   (111685, true, 241115, 1, 104928600),
   (111695, true, 803225, 2, 598233525),
   (111718, true, 1116018, 1, 1173058920),
   (111754, false, 27734375, 18, 122587668125),
   (111755, false, 581405, 3, 625803200),
   (111765, true, 277440, 1, 133752600)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 9 := rfl

end CongruentPoints564

#print axioms CongruentPoints564.on_curve
#print axioms CongruentPoints564.indep
#print axioms CongruentPoints564.count
