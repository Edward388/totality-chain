/-
  bsd/CongruentPoints128.lean — T39 goal G187: points for congruent curves in 24401–24600 with Tunnell A = 2B
  (n = 24409, 24414, 24430, 24431, 24447, 24455, 24465, 24474, 24486, 24490, 24503, 24510, 24518, 24519, 24521, 24530, 24535, 24557, 24559, 24577, 24583, 24595), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints128
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (24409, true, 100489, 2, 7536675),
   (24414, true, 97969, 2, 2449225),
   (24430, true, 1914860926225, 8618, 846932177035815975),
   (24431, true, 34829713116, 665, 6179537903667414),
   (24447, true, 5707047025, 483, 15794310698020),
   (24455, true, 32742485631025, 26199, 160862783352029668700),
   (24465, true, 54289, 1, 11292112),
   (24474, true, 31974, 1, 3679200),
   (24486, true, 117978, 1, 39640608),
   (24490, true, 204490, 1, 91806000),
   (24503, true, 1311025, 1, 1500861420),
   (24510, true, 210786, 1, 96118416),
   (24518, false, 856727, 6, 196536725),
   (24519, true, 114873, 1, 38036592),
   (24521, true, 29929, 1, 2968680),
   (24530, true, 19692684, 19, 78055235148),
   (24535, true, 119434521649, 1118, 39891893109688257),
   (24557, false, 611524, 5, 42418026),
   (24559, true, 1438305625, 236, 16864565722275),
   (24577, false, 2527, 1, 1228920),
   (24583, true, 628849, 5, 105646632),
   (24595, true, 1825685829522025, 6182, 78007975940961940158675)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 22 := rfl

end CongruentPoints128

#print axioms CongruentPoints128.on_curve
#print axioms CongruentPoints128.indep
#print axioms CongruentPoints128.count
