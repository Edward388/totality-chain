/-
  bsd/CongruentPoints264.lean — T39 goal G336: points for congruent curves in 51601–51800 with Tunnell A = 2B
  (n = 51605, 51610, 51626, 51630, 51649, 51673, 51701, 51727, 51742, 51758, 51765, 51779, 51794, 51798), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints264
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (51605, true, 3536405, 1, 6649618800),
   (51610, true, 71983615210, 387, 19201366656690400),
   (51626, true, 175628, 1, 70350468),
   (51630, false, 16820, 1, 6330700),
   (51649, true, 3553225, 3, 6640266880),
   (51673, true, 60674830254025, 3319, 472600027672905557880),
   (51701, true, 1325083620101245225, 385022, 1525308405833349788462214195),
   (51727, true, 16849338025, 258, 2140975466099405),
   (51742, false, 748316151, 310, 134472840434757),
   (51758, true, 54208, 1, 3751440),
   (51765, true, 53235, 1, 2866500),
   (51779, true, 316771, 1, 175888440),
   (51794, true, 83942, 1, 19138776),
   (51798, true, 668233, 2, 519329755)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 14 := rfl

end CongruentPoints264

#print axioms CongruentPoints264.on_curve
#print axioms CongruentPoints264.indep
#print axioms CongruentPoints264.count
