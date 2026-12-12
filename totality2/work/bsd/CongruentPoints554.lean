/-
  bsd/CongruentPoints554.lean — T39 goal G781: points for congruent curves in 109601–109800 with Tunnell A = 2B
  (n = 109649, 109655, 109666, 109678, 109722, 109731, 109735, 109765, 109798), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints554
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (109649, true, 8200591, 3, 23313108700),
   (109655, true, 221430619497025, 21358, 3209835679523623210425),
   (109666, true, 1361802551006881, 73304, 45305317232097165463695),
   (109678, true, 60852314841909733129, 672650, 474695933097554851956627831867),
   (109722, true, 142578, 1, 34378920),
   (109731, true, 50805453, 13, 337144986108),
   (109735, true, 10821369472225, 7434, 29482588069042569175),
   (109765, false, 93636, 1, 17526762),
   (109798, false, 2047743, 28, 123147415425)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 9 := rfl

end CongruentPoints554

#print axioms CongruentPoints554.on_curve
#print axioms CongruentPoints554.indep
#print axioms CongruentPoints554.count
