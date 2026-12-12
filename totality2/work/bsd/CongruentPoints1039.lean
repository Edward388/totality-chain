/-
  bsd/CongruentPoints1039.lean — T39 goal G889: points for congruent curves in 206601–206800 with Tunnell A = 2B
  (n = 206634, 206646, 206647, 206654, 206655, 206661, 206663, 206765, 206770, 206778), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1039
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (206634, true, 1928217637918, 3051, 187708646653874632),
   (206646, true, 5059696, 1, 11371666760),
   (206647, true, 18351080188, 73, 2481470319408990),
   (206654, true, 253750, 1, 74176200),
   (206655, true, 123786345, 22, 811419491475),
   (206661, true, 1146489645181609, 74334, 3464660245211665088525),
   (206663, true, 1620673, 2, 1774636935),
   (206765, true, 42215866225, 148, 8623823270237175),
   (206770, true, 2224445, 1, 3303300825),
   (206778, true, 329472, 1, 147232800)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints1039

#print axioms CongruentPoints1039.on_curve
#print axioms CongruentPoints1039.indep
#print axioms CongruentPoints1039.count
