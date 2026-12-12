/-
  bsd/CongruentPoints1128.lean — T39 goal G898: points for congruent curves in 224401–224600 with Tunnell A = 2B
  (n = 224410, 224417, 224434, 224489, 224495, 224551, 224598), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1128
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (224410, false, 44890, 7, 2329750800),
   (224417, true, 3900497, 4, 3008797785),
   (224434, true, 229842, 1, 23762544),
   (224489, false, 101761, 1, 63831900),
   (224495, false, 125316, 1, 65937102),
   (224551, true, 59632364794417321, 339460, 13119711869652509944945131),
   (224598, false, 164408475, 79, 17849008772595)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 7 := rfl

end CongruentPoints1128

#print axioms CongruentPoints1128.on_curve
#print axioms CongruentPoints1128.indep
#print axioms CongruentPoints1128.count
