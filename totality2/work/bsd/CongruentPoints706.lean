/-
  bsd/CongruentPoints706.lean — T39 goal G842: points for congruent curves in 140001–140200 with Tunnell A = 2B
  (n = 140005, 140014, 140029, 140070, 140090, 140119, 140133, 140151, 140153, 140182, 140194), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints706
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (140005, false, 78400, 1, 32478600),
   (140014, true, 136568135220169, 16148, 1537879182102375061755),
   (140029, true, 1295208121, 76, 36407538574125),
   (140070, true, 213150, 1, 74176200),
   (140090, true, 767290, 1, 660811200),
   (140119, true, 2048767, 1, 2925639276),
   (140133, false, 85683, 1, 32458140),
   (140151, true, 1184913, 2, 1136331567),
   (140153, true, 55770508862418025, 603436, 5311282397982331431265995),
   (140182, false, 3503394, 5, 168468504),
   (140194, false, 619276167, 82, 17686283718957)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 11 := rfl

end CongruentPoints706

#print axioms CongruentPoints706.on_curve
#print axioms CongruentPoints706.indep
#print axioms CongruentPoints706.count
