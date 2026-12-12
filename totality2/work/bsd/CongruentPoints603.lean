/-
  bsd/CongruentPoints603.lean — T39 goal G806: points for congruent curves in 119401–119600 with Tunnell A = 2B
  (n = 119474, 119490, 119527, 119570, 119585, 119595), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints603
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (119474, true, 868562, 1, 801776304),
   (119490, false, 10115, 1, 11974375),
   (119527, true, 322983225, 47, 3343110011760),
   (119570, false, 402190458714, 4273, 1360837831978817016),
   (119585, true, 539115720025, 681, 393742997119087100),
   (119595, true, 54772725, 1, 405364289400)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 6 := rfl

end CongruentPoints603

#print axioms CongruentPoints603.on_curve
#print axioms CongruentPoints603.indep
#print axioms CongruentPoints603.count
