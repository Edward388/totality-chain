/-
  bsd/CongruentPoints712.lean — T39 goal G842: points for congruent curves in 141201–141400 with Tunnell A = 2B
  (n = 141245, 141249, 141262, 141266, 141286, 141290, 141310, 141330, 141341, 141351, 141395), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints712
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (141245, true, 97317805, 7, 957607201200),
   (141249, true, 434882183961241, 44135, 7023166595549949581164),
   (141262, false, 33462, 1, 25105080),
   (141266, true, 175628, 1, 43731372),
   (141286, true, 5937458, 1, 14463647688),
   (141290, true, 161290, 1, 31242000),
   (141310, true, 232608836590, 891, 98276809215566800),
   (141330, true, 282534, 1, 130038552),
   (141341, true, 1286947, 3, 221354884),
   (141351, false, 17165746212, 829, 12527102709002538),
   (141395, true, 178605, 1, 46116000)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 11 := rfl

end CongruentPoints712

#print axioms CongruentPoints712.on_curve
#print axioms CongruentPoints712.indep
#print axioms CongruentPoints712.count
