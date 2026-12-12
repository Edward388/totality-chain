/-
  bsd/CongruentPoints177.lean — T39 goal G240: points for congruent curves in 34201–34400 with Tunnell A = 2B
  (n = 34215, 34221, 34238, 34241, 34255, 34262, 34270, 34279, 34289, 34291, 34306, 34314, 34321, 34333, 34357, 34365, 34374), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints177
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (34215, true, 11236876101025, 17329, 15251577556915294100),
   (34221, true, 88572, 1, 24313014),
   (34238, true, 140777, 2, 12229035),
   (34241, true, 1238593, 1, 1377929232),
   (34255, true, 3228499495, 183, 171472023113300),
   (34262, false, 29571732, 31, 78732586380),
   (34270, true, 31629432240025, 28884, 76075523516914228925),
   (34279, true, 828352, 3, 699675704),
   (34289, true, 6265494591409, 12513, 8084788231890894400),
   (34291, true, 3707307640969, 9022, 4698033790513013475),
   (34306, false, 32258, 1, 2097024),
   (34314, true, 45486, 1, 6368040),
   (34321, true, 155407, 1, 59751384),
   (34333, true, 1151059, 5, 822842748),
   (34357, true, 907137, 4, 687283905),
   (34365, true, 1628901, 1, 2078477676),
   (34374, false, 235298, 41, 28028722456)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 17 := rfl

end CongruentPoints177

#print axioms CongruentPoints177.on_curve
#print axioms CongruentPoints177.indep
#print axioms CongruentPoints177.count
