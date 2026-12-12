/-
  bsd/CongruentPoints1154.lean — T39 goal G900: points for congruent curves in 229601–229800 with Tunnell A = 2B
  (n = 229622, 229702, 229710, 229783), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1154
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (229622, false, 12588443, 13, 130239187155),
   (229702, false, 35708750, 87, 10387211773400),
   (229710, true, 273885, 1, 78057225),
   (229783, true, 36103045633561, 10660, 149807547667183666941)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 4 := rfl

end CongruentPoints1154

#print axioms CongruentPoints1154.on_curve
#print axioms CongruentPoints1154.indep
#print axioms CongruentPoints1154.count
