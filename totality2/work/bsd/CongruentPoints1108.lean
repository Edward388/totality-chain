/-
  bsd/CongruentPoints1108.lean — T39 goal G896: points for congruent curves in 220401–220600 with Tunnell A = 2B
  (n = 220422, 220430, 220439, 220454, 220515, 220539, 220541, 220551), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1108
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (220422, true, 19123878, 7, 69015558240),
   (220430, false, 26535824, 43, 2095084220376),
   (220439, true, 232713, 1, 35977032),
   (220454, false, 133975764, 25, 372351554484),
   (220515, true, 13939440, 7, 32879654100),
   (220539, false, 170584227, 53, 7778288577312),
   (220541, true, 8170171321, 188, 221273585804115),
   (220551, false, 2812329, 5, 7953387156)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 8 := rfl

end CongruentPoints1108

#print axioms CongruentPoints1108.on_curve
#print axioms CongruentPoints1108.indep
#print axioms CongruentPoints1108.count
