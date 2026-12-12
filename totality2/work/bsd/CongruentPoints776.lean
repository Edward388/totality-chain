/-
  bsd/CongruentPoints776.lean — T39 goal G851: points for congruent curves in 154001–154200 with Tunnell A = 2B
  (n = 154009, 154010, 154015, 154039, 154049, 154070, 154110, 154119, 154122, 154146, 154174, 154193, 154198), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints776
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (154009, true, 11859427801, 17, 1291494451436280),
   (154010, false, 7005690, 7, 7425194400),
   (154015, true, 24922510140025, 12519, 30970328997837448900),
   (154039, true, 69356909449, 671, 146670234170640),
   (154049, true, 3895612, 3, 7185456334),
   (154070, false, 3396391, 14, 55299166077),
   (154110, true, 640090, 1, 497043800),
   (154119, true, 436527, 1, 269840844),
   (154122, true, 381121878, 49, 1780621919280),
   (154146, true, 193821, 1, 51728265),
   (154174, false, 38313652, 17, 140785918572),
   (154193, true, 15494700377, 92, 1921891026762915),
   (154198, true, 6666374, 5, 14042460432)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 13 := rfl

end CongruentPoints776

#print axioms CongruentPoints776.on_curve
#print axioms CongruentPoints776.indep
#print axioms CongruentPoints776.count
