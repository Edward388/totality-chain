/-
  bsd/CongruentPoints617.lean — T39 goal G820: points for congruent curves in 122201–122400 with Tunnell A = 2B
  (n = 122230, 122237, 122241, 122271, 122278, 122285, 122322, 122329, 122342, 122351, 122370), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints617
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (122230, false, 2999106, 5, 1014202728),
   (122237, true, 969167475, 89, 1320170834760),
   (122241, false, 44100, 1, 23941890),
   (122271, true, 470234581719075625, 1395889, 278006336988232126018071700),
   (122278, true, 58890650, 17, 361519878720),
   (122285, true, 12575995450225, 10126, 3436734645201292575),
   (122322, true, 75636954, 5, 657273010392),
   (122329, true, 11810141185030428409, 8001840, 30376198268962145761395212173),
   (122342, false, 1423616, 195, 5550616322848),
   (122351, true, 260919409, 21, 4123529117380),
   (122370, true, 3052830, 1, 5329724400)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 11 := rfl

end CongruentPoints617

#print axioms CongruentPoints617.on_curve
#print axioms CongruentPoints617.indep
#print axioms CongruentPoints617.count
