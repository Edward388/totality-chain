/-
  bsd/CongruentPoints526.lean — T39 goal G779: points for congruent curves in 104001–104200 with Tunnell A = 2B
  (n = 104005, 104006, 104011, 104041, 104045, 104071, 104074, 104111, 104115, 104126, 104159, 104195), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints526
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (104005, true, 293379306025, 38, 158907413391077325),
   (104006, true, 208658, 1, 82628568),
   (104011, false, 8836, 1, 9741690),
   (104041, true, 687241, 1, 563156280),
   (104045, false, 90000, 1, 15661500),
   (104071, true, 13685552227120225, 299222, 1172607853980651018220905),
   (104074, true, 126050393, 26, 1174251622467),
   (104111, true, 320572, 1, 171666306),
   (104115, true, 39417939, 19, 74578740588),
   (104126, false, 99275, 1, 9897195),
   (104159, true, 242552563484, 157, 119449537482565290),
   (104195, true, 4772131, 1, 10422334104)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 12 := rfl

end CongruentPoints526

#print axioms CongruentPoints526.on_curve
#print axioms CongruentPoints526.indep
#print axioms CongruentPoints526.count
