/-
  bsd/CongruentPoints631.lean — T39 goal G821: points for congruent curves in 125001–125200 with Tunnell A = 2B
  (n = 125006, 125035, 125105, 125106, 125115, 125151), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints631
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (125006, true, 153328, 1, 34766088),
   (125035, true, 799765, 1, 706431600),
   (125105, true, 525625, 2, 116590875),
   (125106, true, 126150, 1, 5752440),
   (125115, true, 54925485, 13, 375690317400),
   (125151, true, 4377139380962209, 75697, 285678404934691518230840)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 6 := rfl

end CongruentPoints631

#print axioms CongruentPoints631.on_curve
#print axioms CongruentPoints631.indep
#print axioms CongruentPoints631.count
