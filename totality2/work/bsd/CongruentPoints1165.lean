/-
  bsd/CongruentPoints1165.lean — T39 goal G901: points for congruent curves in 231801–232000 with Tunnell A = 2B
  (n = 231842, 231855, 231861, 231870, 231909, 231914, 231933, 231942, 231965, 231990), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1165
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (231842, true, 18268495921, 180, 2250796304972969),
   (231855, true, 284089, 1, 87499412),
   (231861, true, 352947, 1, 158091444),
   (231870, false, 94432721046, 643, 5075847828712008),
   (231909, false, 192027, 1, 56979648),
   (231914, true, 2289169, 2, 3166383705),
   (231933, false, 8823087, 8, 35456905575),
   (231942, false, 2702872500, 271, 874366477112700),
   (231965, false, 765, 1, 6415800),
   (231990, true, 436810, 1, 244613600)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints1165

#print axioms CongruentPoints1165.on_curve
#print axioms CongruentPoints1165.indep
#print axioms CongruentPoints1165.count
