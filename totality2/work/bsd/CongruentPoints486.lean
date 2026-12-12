/-
  bsd/CongruentPoints486.lean — T39 goal G732: points for congruent curves in 96001–96200 with Tunnell A = 2B
  (n = 96011, 96015, 96037, 96069, 96082, 96105, 96126, 96135, 96141, 96159, 96169, 96173, 96198), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints486
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (96011, true, 4848187, 7, 2579307576),
   (96015, true, 105625, 1, 14306500),
   (96037, true, 1959074443293054025, 1037768, 2738232491185951478495831355),
   (96069, true, 53199100, 23, 114728245030),
   (96082, true, 2258368, 1, 3390772560),
   (96105, true, 2863929, 2, 4802808933),
   (96126, false, 109308367178, 1089, 10698901998757336),
   (96135, true, 3553225, 6, 1517227075),
   (96141, true, 13310017, 4, 48233413151),
   (96159, true, 4263049, 6, 5136974045),
   (96169, true, 173972125225, 321, 72445906475750080),
   (96173, true, 200277, 1, 78618540),
   (96198, false, 29244993650, 1819, 54202122098736040)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 13 := rfl

end CongruentPoints486

#print axioms CongruentPoints486.on_curve
#print axioms CongruentPoints486.indep
#print axioms CongruentPoints486.count
