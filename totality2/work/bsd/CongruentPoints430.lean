/-
  bsd/CongruentPoints430.lean — T39 goal G651: points for congruent curves in 84801–85000 with Tunnell A = 2B
  (n = 84841, 84853, 84854, 84882, 84909, 84931, 84937, 84949, 84958, 84990), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints430
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (84841, true, 2848267157761, 198, 4806963087506230105),
   (84853, false, 35898437, 23, 161456600880),
   (84854, true, 77514129, 26, 459012833895),
   (84882, true, 6527094, 5, 15769634328),
   (84909, true, 6847900, 3, 17807993090),
   (84931, false, 660275, 3, 312932620),
   (84937, false, 1207801, 5, 1919368332),
   (84949, true, 32855275, 3, 188273867860),
   (84958, true, 67456652, 13, 541339632300),
   (84990, false, 31974, 1, 14080824)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints430

#print axioms CongruentPoints430.on_curve
#print axioms CongruentPoints430.indep
#print axioms CongruentPoints430.count
