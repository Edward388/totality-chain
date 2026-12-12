/-
  bsd/CongruentPoints931.lean — T39 goal G878: points for congruent curves in 185001–185200 with Tunnell A = 2B
  (n = 185063, 185074, 185079, 185082, 185087, 185115, 185127, 185165, 185190, 185195), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints931
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (185063, true, 47630880025, 497, 2920678128891720),
   (185074, true, 1050625, 2, 764140575),
   (185079, true, 83957679, 7, 764789872860),
   (185082, true, 256368, 1, 89820360),
   (185087, true, 224287, 1, 59993640),
   (185115, true, 112843521, 10, 1182472972569),
   (185127, true, 198927, 1, 32470020),
   (185165, true, 831805876692025, 27984, 23622823050354783667475),
   (185190, false, 97344, 1, 49153104),
   (185195, true, 202005, 1, 36260400)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints931

#print axioms CongruentPoints931.on_curve
#print axioms CongruentPoints931.indep
#print axioms CongruentPoints931.count
