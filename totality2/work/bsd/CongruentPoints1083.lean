/-
  bsd/CongruentPoints1083.lean — T39 goal G893: points for congruent curves in 215401–215600 with Tunnell A = 2B
  (n = 215410, 215446, 215458, 215470, 215490, 215495, 215534, 215537, 215565, 215571, 215574, 215579, 215589, 215599), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1083
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (215410, false, 13994240, 9, 38984514400),
   (215446, true, 413996, 1, 227463060),
   (215458, false, 4950781250, 4559, 315092750977290000),
   (215470, true, 470191347025, 1416, 127235673886155175),
   (215490, true, 453750, 1, 268983000),
   (215495, false, 938489895, 166, 179628584935275),
   (215534, true, 224422, 1, 29623704),
   (215537, false, 10874225, 47, 1569652106520),
   (215565, false, 525, 1, 4939200),
   (215571, true, 472827, 1, 289370124),
   (215574, true, 1057008, 1, 1063878552),
   (215579, true, 2882268, 1, 4879590162),
   (215589, false, 10414019, 89, 5510712048380),
   (215599, true, 6416811025, 133, 413383106303460)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 14 := rfl

end CongruentPoints1083

#print axioms CongruentPoints1083.on_curve
#print axioms CongruentPoints1083.indep
#print axioms CongruentPoints1083.count
