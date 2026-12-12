/-
  bsd/CongruentPoints1120.lean — T39 goal G897: points for congruent curves in 222801–223000 with Tunnell A = 2B
  (n = 222801, 222835, 222838, 222846, 222870, 222873, 222915, 222955, 222981, 222983), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1120
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (222801, true, 1211864830798801, 27710, 41764778240596404448049),
   (222835, true, 664611849715, 447, 540599142312072800),
   (222838, true, 3089900, 1, 5417317620),
   (222846, false, 12117002691, 239, 429307392571335),
   (222870, true, 552330, 1, 375584400),
   (222873, false, 1863225, 29, 255837762180),
   (222915, true, 14340865, 8, 5521233025),
   (222955, true, 10665545, 4, 32825638725),
   (222981, false, 213444, 1, 29805930),
   (222983, true, 192521745529, 705, 69072611002722208)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints1120

#print axioms CongruentPoints1120.on_curve
#print axioms CongruentPoints1120.indep
#print axioms CongruentPoints1120.count
