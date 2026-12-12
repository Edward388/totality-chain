/-
  bsd/CongruentPoints289.lean — T39 goal G362: points for congruent curves in 56601–56800 with Tunnell A = 2B
  (n = 56602, 56630, 56661, 56695, 56715, 56721, 56726, 56729, 56730, 56758, 56766, 56769, 56782, 56785, 56797), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints289
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (56602, false, 2403621346, 335, 288269458937208),
   (56630, true, 654481, 2, 496751079),
   (56661, true, 336633, 2, 144415557),
   (56695, true, 29554196380, 699, 1770725553950150),
   (56715, false, 15, 2, 878625),
   (56721, true, 28984431, 17, 128690873640),
   (56726, false, 293378, 3, 226310104),
   (56729, true, 68471903, 19, 540654146088),
   (56730, true, 167445, 1, 64466325),
   (56758, true, 5136445561, 270, 218124193775059),
   (56766, false, 3750, 1, 3468600),
   (56769, true, 733552, 1, 626385844),
   (56782, false, 1782, 1, 2395800),
   (56785, true, 124025, 1, 38831100),
   (56797, true, 42073213, 27, 48444299540)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 15 := rfl

end CongruentPoints289

#print axioms CongruentPoints289.on_curve
#print axioms CongruentPoints289.indep
#print axioms CongruentPoints289.count
