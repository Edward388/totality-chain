/-
  bsd/CongruentPoints802.lean — T39 goal G856: points for congruent curves in 159201–159400 with Tunnell A = 2B
  (n = 159214, 159217, 159222, 159258, 159285, 159294, 159297, 159302, 159310, 159315, 159321, 159339, 159361, 159391), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints802
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (159214, false, 11309958, 13, 82107518856),
   (159217, true, 10346161737025, 4376, 31801079997525746145),
   (159222, false, 52500, 1, 34442100),
   (159258, true, 229900, 1, 79499420),
   (159285, true, 882525, 1, 815453100),
   (159294, true, 20283436, 9, 70484940100),
   (159297, false, 8199663, 14, 86266731375),
   (159302, true, 44095380121, 470, 5579861331648669),
   (159310, true, 94603529, 22, 533136948933),
   (159315, true, 1164225, 2, 1051295175),
   (159321, true, 535623376118976601, 606309, 389652370522978735452995020),
   (159339, false, 23068587, 31, 727060900608),
   (159361, true, 2121093329298241, 37920, 97115908857665751143711),
   (159391, true, 197684276689, 323, 87582265737815340)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 14 := rfl

end CongruentPoints802

#print axioms CongruentPoints802.on_curve
#print axioms CongruentPoints802.indep
#print axioms CongruentPoints802.count
