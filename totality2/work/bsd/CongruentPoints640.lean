/-
  bsd/CongruentPoints640.lean — T39 goal G831: points for congruent curves in 126801–127000 with Tunnell A = 2B
  (n = 126809, 126817, 126826, 126874, 126905, 126906, 126913, 126966), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints640
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (126809, true, 919941232064089, 27898, 27741266511212308921515),
   (126817, true, 1836721536049, 3530, 1268699674896025407),
   (126826, false, 28322, 11, 2582586552),
   (126874, true, 151838, 1, 32503128),
   (126905, false, 34969, 1, 22812504),
   (126906, true, 34412677, 3, 201761525251),
   (126913, true, 935505414677089, 43375, 27665702901464540607312),
   (126966, true, 44817738, 17, 172279211328)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 8 := rfl

end CongruentPoints640

#print axioms CongruentPoints640.on_curve
#print axioms CongruentPoints640.indep
#print axioms CongruentPoints640.count
