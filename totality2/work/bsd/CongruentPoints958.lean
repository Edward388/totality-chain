/-
  bsd/CongruentPoints958.lean — T39 goal G881: points for congruent curves in 190401–190600 with Tunnell A = 2B
  (n = 190437, 190443, 190445, 190474, 190482, 190495, 190506, 190515, 190554, 190578), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints958
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (190437, true, 141113817, 22, 1269318783915),
   (190443, true, 4627085116, 95, 292227065839414),
   (190445, true, 233285575668721, 12000, 3538425557734070449481),
   (190474, true, 493778035773, 569, 344257959481365897),
   (190482, true, 401157, 1, 223610445),
   (190495, false, 138384, 1, 48699636),
   (190506, true, 193548, 1, 15037308),
   (190515, false, 3627975, 8, 22172339475),
   (190554, false, 112896, 1, 51579360),
   (190578, true, 504874725, 11, 11332401839235)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints958

#print axioms CongruentPoints958.on_curve
#print axioms CongruentPoints958.indep
#print axioms CongruentPoints958.count
