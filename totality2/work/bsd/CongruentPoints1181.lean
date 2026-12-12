/-
  bsd/CongruentPoints1181.lean — T39 goal G903: points for congruent curves in 235001–235200 with Tunnell A = 2B
  (n = 235042, 235046, 235081, 235097, 235110, 235131, 235138, 235155), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1181
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (235042, false, 43137566, 15, 200930621248),
   (235046, true, 4304178, 1, 8916343848),
   (235081, false, 60543, 8, 3701910849),
   (235097, true, 1381764985225, 2408, 265347791643676965),
   (235110, true, 821605725, 59, 2072541983175),
   (235131, true, 113805562584961, 11538, 1167248197482635671975),
   (235138, true, 912960305244289, 62230, 1986891608113041333087),
   (235155, true, 4028989, 3, 6881513212)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 8 := rfl

end CongruentPoints1181

#print axioms CongruentPoints1181.on_curve
#print axioms CongruentPoints1181.indep
#print axioms CongruentPoints1181.count
