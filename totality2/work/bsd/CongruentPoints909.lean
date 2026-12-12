/-
  bsd/CongruentPoints909.lean — T39 goal G876: points for congruent curves in 180601–180800 with Tunnell A = 2B
  (n = 180605, 180634, 180635, 180642, 180669, 180685, 180687, 180705, 180735, 180785), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints909
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (180605, false, 315005, 3, 894990700),
   (180634, true, 107934053386, 477, 32788522301584400),
   (180635, false, 176400, 1, 16331700),
   (180642, true, 629442, 1, 478375920),
   (180669, false, 73947, 1, 44826012),
   (180685, true, 1371993084180625, 86994, 4147557333151291483375),
   (180687, true, 34115937025, 57, 6300451158733720),
   (180705, true, 310993305, 41, 1175554692900),
   (180735, false, 42135, 2, 148144275),
   (180785, true, 256025, 1, 91730100)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints909

#print axioms CongruentPoints909.on_curve
#print axioms CongruentPoints909.indep
#print axioms CongruentPoints909.count
