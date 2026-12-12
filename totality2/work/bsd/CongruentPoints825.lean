/-
  bsd/CongruentPoints825.lean — T39 goal G858: points for congruent curves in 163801–164000 with Tunnell A = 2B
  (n = 163821, 163830, 163910, 163911, 163959, 163982), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints825
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (163821, true, 132203547, 11, 1502889922296),
   (163830, true, 4226814, 5, 2147221512),
   (163910, true, 1656490, 3, 969799600),
   (163911, false, 2170186607, 516, 2030572162737593),
   (163959, true, 6221824, 5, 11675488832),
   (163982, true, 184093, 1, 35898135)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 6 := rfl

end CongruentPoints825

#print axioms CongruentPoints825.on_curve
#print axioms CongruentPoints825.indep
#print axioms CongruentPoints825.count
