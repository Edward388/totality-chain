/-
  bsd/CongruentPoints120.lean — T39 goal G179: points for congruent curves in 22801–23000 with Tunnell A = 2B
  (n = 22810, 22814, 22829, 22830, 22845, 22855, 22862, 22865, 22866, 22870, 22879, 22890, 22895, 22919, 22933, 22935, 22945, 22949, 22954, 22989), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints120
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (22810, false, 14400, 1, 2122800),
   (22814, true, 2958850, 9, 3974929120),
   (22829, true, 77710486725, 1781, 7861601564777520),
   (22830, false, 19220, 1, 1708100),
   (22845, false, 8405, 1, 1947500),
   (22855, true, 426409, 3, 243905948),
   (22862, true, 113600, 1, 37505040),
   (22865, true, 1809025, 7, 1910330400),
   (22866, true, 127308, 1, 44685108),
   (22870, false, 16820, 1, 2009700),
   (22879, true, 281199361, 79, 4062278176320),
   (22890, true, 2851440, 7, 4426860600),
   (22895, true, 3524048790025, 3422, 6596330409261479325),
   (22919, true, 303792106514689, 115034, 306409211690051593305),
   (22933, true, 23275, 1, 606480),
   (22935, false, 5098335, 23, 24858711900),
   (22945, false, 20736, 1, 1414512),
   (22949, true, 81917881369, 1716, 13252312351956995),
   (22954, true, 4482018, 7, 9185148888),
   (22989, true, 3164187, 1, 5628358476)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 20 := rfl

end CongruentPoints120

#print axioms CongruentPoints120.on_curve
#print axioms CongruentPoints120.indep
#print axioms CongruentPoints120.count
