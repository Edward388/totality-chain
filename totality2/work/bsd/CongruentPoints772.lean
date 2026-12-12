/-
  bsd/CongruentPoints772.lean — T39 goal G848: points for congruent curves in 153201–153400 with Tunnell A = 2B
  (n = 153230, 153231, 153255, 153258, 153265, 153294, 153301, 153330, 153331, 153335, 153374, 153381), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints772
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (153230, true, 26366704, 11, 96261793992),
   (153231, true, 10284596569, 226, 676660898341675),
   (153255, true, 295252500720, 1013, 135779366081425500),
   (153258, true, 1564458, 1, 1947385440),
   (153265, true, 507964, 1, 345161538),
   (153294, true, 168432, 1, 28641096),
   (153301, true, 283146947, 41, 1974100514484),
   (153330, true, 183750, 1, 43407000),
   (153331, true, 1618803, 1, 2050378512),
   (153335, true, 4855275224838025, 86991, 328511125882816594377400),
   (153374, false, 92776346, 27, 601054185160),
   (153381, false, 116444387, 87, 12464466352532)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 12 := rfl

end CongruentPoints772

#print axioms CongruentPoints772.on_curve
#print axioms CongruentPoints772.indep
#print axioms CongruentPoints772.count
