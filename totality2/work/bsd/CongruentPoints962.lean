/-
  bsd/CongruentPoints962.lean — T39 goal G881: points for congruent curves in 191201–191400 with Tunnell A = 2B
  (n = 191230, 191238, 191254, 191269, 191314, 191369), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints962
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (191230, true, 56259866, 17, 78988851864),
   (191238, true, 299538, 1, 126177480),
   (191254, false, 6422, 1, 15317952),
   (191269, false, 97344, 1, 51369240),
   (191314, true, 231886, 1, 63099120),
   (191369, true, 136270812373081, 26000, 499963757886874754979)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 6 := rfl

end CongruentPoints962

#print axioms CongruentPoints962.on_curve
#print axioms CongruentPoints962.indep
#print axioms CongruentPoints962.count
