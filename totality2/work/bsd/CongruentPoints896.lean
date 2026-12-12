/-
  bsd/CongruentPoints896.lean — T39 goal G875: points for congruent curves in 178001–178200 with Tunnell A = 2B
  (n = 178009, 178035, 178082, 178111, 178145, 178189), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints896
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (178009, false, 6084, 1, 13876590),
   (178035, true, 37445265, 4, 228473098425),
   (178082, false, 176400, 1, 10255560),
   (178111, true, 134910962689384729, 36942, 49553023359597710411101195),
   (178145, true, 30961601, 10, 140906246151),
   (178189, false, 7669475, 137, 9261977060160)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 6 := rfl

end CongruentPoints896

#print axioms CongruentPoints896.on_curve
#print axioms CongruentPoints896.indep
#print axioms CongruentPoints896.count
