/-
  bsd/CongruentPoints971.lean — T39 goal G882: points for congruent curves in 193001–193200 with Tunnell A = 2B
  (n = 193006, 193017, 193030, 193065, 193091, 193094, 193110, 193193), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints971
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (193006, true, 380556, 1, 202328940),
   (193017, true, 10161463167025, 5019, 28442949984649207720),
   (193030, false, 41587586, 15, 80749618712),
   (193065, true, 15902570985, 76, 2000463362961525),
   (193091, true, 6764898001, 44, 555555925112295),
   (193094, true, 377542, 1, 199342176),
   (193110, false, 2014697319, 236, 474217377874371),
   (193193, true, 7805190393, 124, 637672599729165)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 8 := rfl

end CongruentPoints971

#print axioms CongruentPoints971.on_curve
#print axioms CongruentPoints971.indep
#print axioms CongruentPoints971.count
