/-
  bsd/CongruentPoints602.lean — T39 goal G806: points for congruent curves in 119201–119400 with Tunnell A = 2B
  (n = 119210, 119213, 119255, 119301, 119335, 119341, 119355, 119399), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints602
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (119210, true, 54057150, 13, 368813915400),
   (119213, true, 201780043013, 1157, 55468418757207000),
   (119255, true, 180625, 1, 57655500),
   (119301, true, 139932, 1, 27356706),
   (119335, true, 6401431311025, 1349, 16186970705113214400),
   (119341, false, 47291, 7, 1271630100),
   (119355, true, 14521525, 7, 50651079200),
   (119399, true, 2775389857716961, 815, 146213002387464094053084)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 8 := rfl

end CongruentPoints602

#print axioms CongruentPoints602.on_curve
#print axioms CongruentPoints602.indep
#print axioms CongruentPoints602.count
