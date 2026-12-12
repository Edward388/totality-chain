/-
  bsd/CongruentPoints656.lean — T39 goal G836: points for congruent curves in 130001–130200 with Tunnell A = 2B
  (n = 130011, 130045, 130065, 130074, 130123, 130139, 130145, 130146, 130151, 130174), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints656
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (130011, true, 222789, 1, 85395240),
   (130045, false, 107824975, 38, 1596451087425),
   (130065, true, 142129, 1, 21603608),
   (130074, true, 409374, 1, 248353560),
   (130123, true, 970652537089, 510, 955721868192502937),
   (130139, true, 7579617721, 30, 659810308202981),
   (130145, true, 3390150625, 38, 197088002531625),
   (130146, true, 475212, 1, 315065556),
   (130151, false, 99225, 1, 26530560),
   (130174, false, 9702, 1, 12786312)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints656

#print axioms CongruentPoints656.on_curve
#print axioms CongruentPoints656.indep
#print axioms CongruentPoints656.count
