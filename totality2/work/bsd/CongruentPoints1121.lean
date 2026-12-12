/-
  bsd/CongruentPoints1121.lean — T39 goal G897: points for congruent curves in 223001–223200 with Tunnell A = 2B
  (n = 223001, 223006, 223015, 223022, 223034, 223054, 223135, 223163, 223169, 223190), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1121
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (223001, true, 2428835872134841, 87080, 85924869950033435922861),
   (223006, true, 334562, 1, 144255936),
   (223015, true, 5598780625, 122, 337362228296625),
   (223022, false, 2875099, 5, 8100085149),
   (223034, true, 134242124, 17, 1364344870020),
   (223054, true, 270126973, 7, 4436047052793),
   (223135, true, 2419766778765625, 85814, 87378242061427154686875),
   (223163, true, 10190363969617032601, 721180, 32527925881169758523088636099),
   (223169, false, 489845313, 47, 1228533611256),
   (223190, false, 2043371, 5, 7421973867)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints1121

#print axioms CongruentPoints1121.on_curve
#print axioms CongruentPoints1121.indep
#print axioms CongruentPoints1121.count
