/-
  bsd/CongruentPoints847.lean — T39 goal G870: points for congruent curves in 168201–168400 with Tunnell A = 2B
  (n = 168205, 168206, 168265, 168270, 168305, 168373), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints847
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (168205, true, 1058522034025, 958, 1077411489552126675),
   (168206, true, 295990079728, 467, 159791779082480328),
   (168265, false, 532900, 17, 35496735450),
   (168270, false, 15617231, 24, 378023667497),
   (168305, false, 94864, 1, 42819084),
   (168373, true, 206930417, 2, 2976694048545)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 6 := rfl

end CongruentPoints847

#print axioms CongruentPoints847.on_curve
#print axioms CongruentPoints847.indep
#print axioms CongruentPoints847.count
