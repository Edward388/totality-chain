/-
  bsd/CongruentPoints928.lean — T39 goal G878: points for congruent curves in 184401–184600 with Tunnell A = 2B
  (n = 184465, 184470, 184481, 184506, 184507, 184566, 184569), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints928
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (184465, true, 1809025, 3, 966490100),
   (184470, true, 278850, 1, 110424600),
   (184481, true, 292681, 1, 122926020),
   (184506, false, 69135738, 71, 7712148369744),
   (184507, true, 4612175569, 60, 309961422377497),
   (184566, true, 212268, 1, 48306132),
   (184569, false, 45177, 1, 38036592)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 7 := rfl

end CongruentPoints928

#print axioms CongruentPoints928.on_curve
#print axioms CongruentPoints928.indep
#print axioms CongruentPoints928.count
