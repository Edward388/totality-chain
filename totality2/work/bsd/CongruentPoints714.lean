/-
  bsd/CongruentPoints714.lean — T39 goal G842: points for congruent curves in 141601–141800 with Tunnell A = 2B
  (n = 141630, 141661, 141666, 141681, 141698, 141701, 141702, 141710, 141717, 141726, 141729, 141789), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints714
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (141630, false, 124820, 1, 23644700),
   (141661, false, 24336, 1, 21770580),
   (141666, true, 212268, 1, 72830268),
   (141681, true, 13179875025, 56, 1512237556504935),
   (141698, true, 1450658851489, 2310, 1491116105532429487),
   (141701, true, 920173992049, 274, 882624350479495455),
   (141702, false, 132098, 1, 18637640),
   (141710, true, 398672274025, 572, 250015528547577525),
   (141717, false, 4770363, 19, 111252204180),
   (141726, false, 853769748, 187, 142646574688956),
   (141729, false, 5000975, 16, 80363887415),
   (141789, false, 71011875, 149, 26519787033300)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 12 := rfl

end CongruentPoints714

#print axioms CongruentPoints714.on_curve
#print axioms CongruentPoints714.indep
#print axioms CongruentPoints714.count
