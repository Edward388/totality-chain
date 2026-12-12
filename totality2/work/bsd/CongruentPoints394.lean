/-
  bsd/CongruentPoints394.lean — T39 goal G601: points for congruent curves in 77601–77800 with Tunnell A = 2B
  (n = 77602, 77610, 77637, 77638, 77649, 77686, 77691, 77695, 77727, 77735, 77749, 77758, 77770, 77794), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints394
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (77602, true, 80802, 1, 6399840),
   (77610, true, 610090, 1, 472659200),
   (77637, true, 20498755900, 339, 2642303616122170),
   (77638, true, 4675462, 7, 5877086160),
   (77649, true, 819025, 2, 685851535),
   (77686, true, 54057150, 11, 391392362760),
   (77691, true, 37667868, 17, 185624562942),
   (77695, true, 370025, 2, 122166675),
   (77727, true, 7975433494561, 7350, 19148827117294332809),
   (77735, false, 44100, 1, 13443150),
   (77749, true, 94192, 1, 16318764),
   (77758, true, 36140674, 15, 190112144032),
   (77770, true, 714070, 1, 599818800),
   (77794, false, 15842, 1, 9586368)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 14 := rfl

end CongruentPoints394

#print axioms CongruentPoints394.on_curve
#print axioms CongruentPoints394.indep
#print axioms CongruentPoints394.count
