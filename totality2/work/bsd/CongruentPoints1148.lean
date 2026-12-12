/-
  bsd/CongruentPoints1148.lean — T39 goal G900: points for congruent curves in 228401–228600 with Tunnell A = 2B
  (n = 228410, 228417, 228486, 228495, 228514, 228558, 228566), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1148
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (228410, false, 4374734, 9, 37599516136),
   (228417, true, 466884348, 41, 5739175847790),
   (228486, true, 229842, 1, 11951784),
   (228495, true, 267159319210081, 22729, 3917354699368132864696),
   (228514, false, 11188350, 7, 1487628960),
   (228558, true, 786258, 1, 667077840),
   (228566, true, 81307005497931889, 416302, 20246628202395688507221015)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 7 := rfl

end CongruentPoints1148

#print axioms CongruentPoints1148.on_curve
#print axioms CongruentPoints1148.indep
#print axioms CongruentPoints1148.count
