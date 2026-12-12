/-
  bsd/CongruentPoints826.lean — T39 goal G859: points for congruent curves in 164001–164200 with Tunnell A = 2B
  (n = 164013, 164041, 164065, 164086, 164119, 164162, 164189), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints826
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (164013, true, 5261541378025, 4356, 9731420133825532555),
   (164041, true, 5757067573321, 1841, 13748878370122455960),
   (164065, true, 417282921, 47, 4224943210356),
   (164086, false, 15028, 1, 20030556),
   (164119, true, 10086073, 7, 19333078008),
   (164162, true, 5340400, 1, 12335461320),
   (164189, true, 73045880021, 215, 19635256902978444)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 7 := rfl

end CongruentPoints826

#print axioms CongruentPoints826.on_curve
#print axioms CongruentPoints826.indep
#print axioms CongruentPoints826.count
