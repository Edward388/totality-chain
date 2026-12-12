/-
  bsd/CongruentPoints584.lean — T39 goal G786: points for congruent curves in 115601–115800 with Tunnell A = 2B
  (n = 115607, 115609, 115617, 115634, 115681, 115685, 115699, 115702, 115714, 115721, 115759, 115773, 115779, 115782), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints584
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (115607, true, 198025, 1, 71545320),
   (115609, true, 4112528641, 18, 263721409709095),
   (115617, true, 158538770697, 1096, 30445274436812955),
   (115634, true, 204404209, 26, 2700231856425),
   (115681, false, 84100, 1, 23034990),
   (115685, true, 5418303675625, 6066, 7803186898407929875),
   (115699, true, 474721, 2, 72851415),
   (115702, true, 124002, 1, 15706920),
   (115714, false, 3574350, 29, 183860018160),
   (115721, true, 199534636249, 391, 88779691982861880),
   (115759, true, 271441, 1, 127915920),
   (115773, true, 5750059, 5, 11914122248),
   (115779, true, 5542130513929, 3276, 12714987050009320805),
   (115782, true, 670482, 1, 540762840)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 14 := rfl

end CongruentPoints584

#print axioms CongruentPoints584.on_curve
#print axioms CongruentPoints584.indep
#print axioms CongruentPoints584.count
