/-
  bsd/CongruentPoints600.lean — T39 goal G806: points for congruent curves in 118801–119000 with Tunnell A = 2B
  (n = 118826, 118830, 118847, 118851, 118929, 118963, 118965, 118985), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints600
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (118826, true, 172197, 1, 51716499),
   (118830, false, 142970, 9, 3639030200),
   (118847, true, 248897, 1, 109103280),
   (118851, false, 167404725, 53, 3737258208360),
   (118929, true, 86652348, 23, 554672532798),
   (118963, true, 4649194225, 138, 276820809451615),
   (118965, true, 1750485, 1, 2310640200),
   (118985, true, 489985, 2, 81531225)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 8 := rfl

end CongruentPoints600

#print axioms CongruentPoints600.on_curve
#print axioms CongruentPoints600.indep
#print axioms CongruentPoints600.count
