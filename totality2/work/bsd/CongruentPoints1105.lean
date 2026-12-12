/-
  bsd/CongruentPoints1105.lean — T39 goal G895: points for congruent curves in 219801–220000 with Tunnell A = 2B
  (n = 219811, 219830, 219883, 219913, 219926, 219934, 219945, 219966), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1105
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (219811, true, 995084397, 67, 4058617560564),
   (219830, false, 113936020, 47, 5038689885900),
   (219883, true, 31444155625, 378, 228406573161325),
   (219913, false, 112755856799, 780, 24184527825734801),
   (219926, false, 175409568747, 1247, 122955040338737397),
   (219934, true, 34615152, 1, 203652899736),
   (219945, true, 2864896, 3, 3505435856),
   (219966, false, 77782686, 23, 763275929760)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 8 := rfl

end CongruentPoints1105

#print axioms CongruentPoints1105.on_curve
#print axioms CongruentPoints1105.indep
#print axioms CongruentPoints1105.count
