/-
  bsd/CongruentPoints1152.lean — T39 goal G900: points for congruent curves in 229201–229400 with Tunnell A = 2B
  (n = 229245, 229281, 229299, 229313, 229326, 229339, 229341, 229354, 229361), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1152
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (229245, true, 857820, 1, 765604350),
   (229281, true, 580279921, 46, 7668702918305),
   (229299, true, 7708827, 1, 21393913716),
   (229313, true, 297025, 1, 102887280),
   (229326, false, 171363, 1, 63086679),
   (229339, false, 83369099, 103, 22202394510120),
   (229341, false, 63, 2, 7281351),
   (229354, true, 1822740307921, 2230, 1919557683281203719),
   (229361, true, 164910559, 9, 2104258732840)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 9 := rfl

end CongruentPoints1152

#print axioms CongruentPoints1152.on_curve
#print axioms CongruentPoints1152.indep
#print axioms CongruentPoints1152.count
