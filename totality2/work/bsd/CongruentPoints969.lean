/-
  bsd/CongruentPoints969.lean — T39 goal G882: points for congruent curves in 192601–192800 with Tunnell A = 2B
  (n = 192603, 192622, 192634, 192647, 192665, 192673, 192713, 192729, 192731, 192759, 192761, 192786), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints969
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (192603, false, 11724975, 14, 122870245455),
   (192622, false, 249684966, 485, 715943857707048),
   (192634, false, 6578234, 7, 17361829680),
   (192647, true, 670788377532, 1837, 135388850775630270),
   (192665, false, 4084839, 10, 38054236341),
   (192673, true, 12167193025, 174, 1177799202357895),
   (192713, true, 1755625, 1, 2312146200),
   (192729, false, 242820219408, 2297, 486589340620381284),
   (192731, true, 1063931, 1, 1079257080),
   (192759, false, 1979649, 85, 1959504091776),
   (192761, true, 843653575143007225, 1955408, 377053402574760320988277005),
   (192786, true, 193548, 1, 7548372)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 12 := rfl

end CongruentPoints969

#print axioms CongruentPoints969.on_curve
#print axioms CongruentPoints969.indep
#print axioms CongruentPoints969.count
