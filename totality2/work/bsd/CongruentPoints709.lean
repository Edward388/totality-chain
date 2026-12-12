/-
  bsd/CongruentPoints709.lean — T39 goal G842: points for congruent curves in 140601–140800 with Tunnell A = 2B
  (n = 140621, 140635, 140646, 140651, 140655, 140671, 140686, 140691, 140709, 140730, 140745, 140753, 140766), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints709
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (140621, false, 2704, 1, 7310940),
   (140635, true, 145475, 1, 14193300),
   (140646, false, 22754358, 13, 32776478064),
   (140651, true, 141148, 1, 4446162),
   (140655, true, 304769003520, 737, 162878206844606400),
   (140671, true, 8254129, 7, 13045718400),
   (140686, false, 19600, 1, 19503960),
   (140691, true, 2370963, 1, 3644359488),
   (140709, false, 25000100, 23, 350556449390),
   (140730, true, 477405, 1, 315203175),
   (140745, false, 21210255, 146, 13816587066975),
   (140753, true, 5769363538285503025, 4064872, 12681916312043829867333407145),
   (140766, true, 60223488, 1, 467355837312)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 13 := rfl

end CongruentPoints709

#print axioms CongruentPoints709.on_curve
#print axioms CongruentPoints709.indep
#print axioms CongruentPoints709.count
