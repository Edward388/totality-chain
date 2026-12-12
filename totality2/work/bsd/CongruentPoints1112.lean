/-
  bsd/CongruentPoints1112.lean — T39 goal G896: points for congruent curves in 221201–221400 with Tunnell A = 2B
  (n = 221214, 221254, 221277, 221286, 221323, 221331, 221351, 221354), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1112
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (221214, false, 744464, 25, 119291137784),
   (221254, false, 69696, 1, 55437360),
   (221277, true, 277725, 1, 88446960),
   (221286, false, 177141822, 29, 759287446632),
   (221323, false, 220900, 1, 6428190),
   (221331, false, 2090000, 9, 25741213300),
   (221351, true, 43512083984161, 8058, 270911612357962222985),
   (221354, true, 6429698, 1, 16294023768)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 8 := rfl

end CongruentPoints1112

#print axioms CongruentPoints1112.on_curve
#print axioms CongruentPoints1112.indep
#print axioms CongruentPoints1112.count
