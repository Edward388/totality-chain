/-
  bsd/CongruentPoints1095.lean — T39 goal G894: points for congruent curves in 217801–218000 with Tunnell A = 2B
  (n = 217806, 217833, 217855, 217927, 217930, 217937, 217959, 217985, 217986, 217987), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1095
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (217806, false, 1922, 11, 1155398768),
   (217833, true, 347967, 1, 160064820),
   (217855, true, 406507844380, 1197, 166033354206584150),
   (217927, true, 235225, 1, 42939960),
   (217930, true, 218880, 1, 9530400),
   (217937, true, 446894906932321, 44265, 2785807436052124631744),
   (217959, true, 54417097, 3, 401162839084),
   (217985, true, 16347830130025, 1599, 66059857487379445100),
   (217986, true, 271002, 1, 83818296),
   (217987, true, 115072916497, 134, 39012905452868655)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints1095

#print axioms CongruentPoints1095.on_curve
#print axioms CongruentPoints1095.indep
#print axioms CongruentPoints1095.count
