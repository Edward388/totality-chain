/-
  bsd/CongruentPoints282.lean — T39 goal G355: points for congruent curves in 55201–55400 with Tunnell A = 2B
  (n = 55205, 55230, 55245, 55261, 55279, 55290, 55311, 55335, 55345, 55354, 55361, 55365, 55366, 55393), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints282
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (55205, true, 1474245, 1, 1788750600),
   (55230, true, 2075070, 1, 2988100800),
   (55245, true, 44055070005, 131, 9244709278286400),
   (55261, true, 37977624901, 685, 5407459285092024),
   (55279, true, 78652, 1, 15691074),
   (55290, true, 56454, 1, 2709792),
   (55311, false, 181922823, 79, 3956901068484),
   (55335, true, 57660, 1, 3892050),
   (55345, true, 889530625, 122, 10012162577625),
   (55354, true, 320346, 1, 178585680),
   (55361, true, 696348, 1, 579245478),
   (55365, false, 178215, 2, 55500075),
   (55366, false, 174375, 2, 57011325),
   (55393, true, 587820025, 102, 2806622511355)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 14 := rfl

end CongruentPoints282

#print axioms CongruentPoints282.on_curve
#print axioms CongruentPoints282.indep
#print axioms CongruentPoints282.count
