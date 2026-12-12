/-
  bsd/CongruentPoints217.lean — T39 goal G284: points for congruent curves in 42201–42400 with Tunnell A = 2B
  (n = 42211, 42217, 42218, 42230, 42294, 42295, 42305, 42315, 42330, 42333, 42334, 42335, 42347, 42365, 42367, 42377), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints217
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (42211, true, 45253, 1, 3469908),
   (42217, true, 185983, 1, 78112860),
   (42218, true, 11265100, 9, 36025467940),
   (42230, true, 263156245, 53, 3810622044075),
   (42294, true, 1258432, 3, 1345578416),
   (42295, true, 2903593225, 262, 2231161501725),
   (42305, true, 22225991658025, 15598, 92870369608728594675),
   (42315, true, 53235, 1, 7452900),
   (42330, true, 234226, 1, 111491576),
   (42333, true, 10679452, 13, 25911103330),
   (42334, false, 32609258, 849, 174250846438856),
   (42335, true, 5300239950625, 6747, 11367151236386069500),
   (42347, true, 137853, 1, 48708060),
   (42365, false, 3356224, 17, 21570871176),
   (42367, true, 138415225, 18, 1620427344965),
   (42377, true, 2088025, 7, 316940520)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 16 := rfl

end CongruentPoints217

#print axioms CongruentPoints217.on_curve
#print axioms CongruentPoints217.indep
#print axioms CongruentPoints217.count
