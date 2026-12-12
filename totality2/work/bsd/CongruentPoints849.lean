/-
  bsd/CongruentPoints849.lean — T39 goal G870: points for congruent curves in 168601–168800 with Tunnell A = 2B
  (n = 168630, 168654, 168686, 168721, 168729, 168735, 168773, 168774), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints849
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (168630, true, 1758570, 1, 2321312400),
   (168654, false, 79350, 1, 41921640),
   (168686, true, 521486, 1, 356339760),
   (168721, false, 19663, 1, 23497656),
   (168729, true, 245977313521, 68, 121994540715829175),
   (168735, false, 10761135, 8, 2965537575),
   (168773, true, 4743073648, 51, 325253332317340),
   (168774, false, 6127476, 7, 13747958820)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 8 := rfl

end CongruentPoints849

#print axioms CongruentPoints849.on_curve
#print axioms CongruentPoints849.indep
#print axioms CongruentPoints849.count
