/-
  bsd/CongruentPoints592.lean — T39 goal G797: points for congruent curves in 117201–117400 with Tunnell A = 2B
  (n = 117201, 117231, 117253, 117254, 117255, 117271, 117294, 117327, 117363, 117390, 117391, 117397), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints592
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (117201, true, 153645965950801, 32770, 1092385850801473320049),
   (117231, true, 15882903, 1, 63296980812),
   (117253, true, 965471980482025, 12354, 29994035163491113380755),
   (117254, true, 88493374, 15, 794610269432),
   (117255, false, 5625, 1, 8784000),
   (117271, false, 10130463, 268, 26808625615569),
   (117294, false, 3106388, 11, 24407817796),
   (117327, false, 32079, 5, 525318156),
   (117363, true, 3470205372, 163, 89708200373610),
   (117390, true, 212940, 1, 81981900),
   (117391, true, 8497809, 1, 24769600680),
   (117397, true, 3477342961, 90, 197239390962209)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 12 := rfl

end CongruentPoints592

#print axioms CongruentPoints592.on_curve
#print axioms CongruentPoints592.indep
#print axioms CongruentPoints592.count
