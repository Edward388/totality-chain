/-
  bsd/CongruentPoints765.lean — T39 goal G847: points for congruent curves in 151801–152000 with Tunnell A = 2B
  (n = 151810, 151845, 151885, 151886, 151951, 151970, 151986), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints765
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (151810, true, 20313964, 9, 72877269212),
   (151845, true, 23201916, 11, 68248435914),
   (151885, true, 85839947050225, 5886, 793810121253905310175),
   (151886, true, 2147544133, 111, 48820718454893),
   (151951, false, 141376, 1, 20941320),
   (151970, true, 1478750, 1, 1788696000),
   (151986, true, 23713615650, 299, 2992802858033760)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 7 := rfl

end CongruentPoints765

#print axioms CongruentPoints765.on_curve
#print axioms CongruentPoints765.indep
#print axioms CongruentPoints765.count
