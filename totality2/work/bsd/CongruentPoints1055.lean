/-
  bsd/CongruentPoints1055.lean — T39 goal G890: points for congruent curves in 209801–210000 with Tunnell A = 2B
  (n = 209831, 209874, 209879, 209914, 209954, 209989), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1055
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (209831, true, 3128697, 1, 5521617816),
   (209874, true, 212268, 1, 14646492),
   (209879, true, 27882654361, 329, 2699505062494680),
   (209914, false, 1039682, 17, 61848008712),
   (209954, false, 1296, 1, 7558200),
   (209989, true, 8997221, 5, 21917230356)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 6 := rfl

end CongruentPoints1055

#print axioms CongruentPoints1055.on_curve
#print axioms CongruentPoints1055.indep
#print axioms CongruentPoints1055.count
