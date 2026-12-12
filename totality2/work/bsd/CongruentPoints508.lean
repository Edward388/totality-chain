/-
  bsd/CongruentPoints508.lean — T39 goal G767: points for congruent curves in 100401–100600 with Tunnell A = 2B
  (n = 100457, 100461, 100465, 100470, 100487, 100490, 100518, 100529, 100538, 100542, 100590, 100594, 100595), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints508
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (100457, true, 537993, 1, 387666840),
   (100461, false, 98283, 1, 6522516),
   (100465, true, 1221025, 3, 906740900),
   (100470, false, 1860531, 5, 2301632703),
   (100487, true, 2260527025, 104, 94238720135145),
   (100490, true, 106402932090, 517, 33583999851292800),
   (100518, false, 293378, 73, 290137099960),
   (100529, true, 1352572, 3, 1169298494),
   (100538, false, 195191717850, 1553, 63558528439726320),
   (100542, true, 249600, 1, 114135840),
   (100590, true, 718725, 1, 603321075),
   (100594, true, 69309266, 25, 242859668064),
   (100595, true, 84602224, 25, 520693452132)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 13 := rfl

end CongruentPoints508

#print axioms CongruentPoints508.on_curve
#print axioms CongruentPoints508.indep
#print axioms CongruentPoints508.count
