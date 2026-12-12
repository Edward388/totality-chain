/-
  bsd/CongruentPoints794.lean — T39 goal G855: points for congruent curves in 157601–157800 with Tunnell A = 2B
  (n = 157601, 157605, 157607, 157610, 157638, 157645, 157683, 157695, 157697, 157705, 157751, 157759), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints794
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (157601, true, 160801, 1, 12799920),
   (157605, false, 20578926144, 797, 14054748107122296),
   (157607, true, 372229888, 21, 7055220728240),
   (157610, true, 1082410, 1, 1114125600),
   (157638, true, 64211212, 7, 510800191460),
   (157645, true, 121229005, 21, 1093485625100),
   (157683, true, 189998673716587129, 1085320, 17440631965648419183288883),
   (157695, false, 127449, 1, 33153876),
   (157697, true, 949375, 1, 912181200),
   (157705, true, 20968488025, 242, 2725939530828075),
   (157751, false, 20449, 1, 22368060),
   (157759, true, 114690793, 13, 1194619299888)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 12 := rfl

end CongruentPoints794

#print axioms CongruentPoints794.on_curve
#print axioms CongruentPoints794.indep
#print axioms CongruentPoints794.count
