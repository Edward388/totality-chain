/-
  bsd/CongruentPoints622.lean — T39 goal G820: points for congruent curves in 123201–123400 with Tunnell A = 2B
  (n = 123205, 123222, 123234, 123270, 123279, 123281, 123310, 123315, 123321, 123326, 123343, 123398), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints622
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (123205, true, 1102572025, 38, 36131156921925),
   (123222, false, 1862982, 13, 28309644000),
   (123234, true, 133215954, 13, 1518661875600),
   (123270, true, 43415694, 11, 268656314472),
   (123279, true, 2007889, 4, 532090585),
   (123281, true, 116737472, 23, 1046117596776),
   (123310, true, 727529, 2, 456160683),
   (123315, false, 212415, 2, 205176825),
   (123321, false, 8448, 1, 11308176),
   (123326, true, 5398974, 1, 12541616640),
   (123343, false, 256036, 5, 1554901062),
   (123398, true, 399942398, 49, 5372616525480)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 12 := rfl

end CongruentPoints622

#print axioms CongruentPoints622.on_curve
#print axioms CongruentPoints622.indep
#print axioms CongruentPoints622.count
