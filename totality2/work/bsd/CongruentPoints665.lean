/-
  bsd/CongruentPoints665.lean — T39 goal G836: points for congruent curves in 131801–132000 with Tunnell A = 2B
  (n = 131818, 131833, 131835, 131838, 131839, 131878, 131885, 131943, 131945), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints665
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (131818, true, 10077148225, 274, 190752987308865),
   (131833, true, 2975745078461388025, 1776432, 5082849659429427385014616205),
   (131835, true, 132540, 1, 4970250),
   (131838, true, 1087212, 1, 1125264420),
   (131839, true, 9026710081, 161, 793782318106560),
   (131878, true, 38313328438, 27, 7499347128380800),
   (131885, true, 3082868491252225, 22678, 171130476906760417260825),
   (131943, true, 75119548, 17, 560955224690),
   (131945, true, 6997638543025, 1538, 18492466869059368575)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 9 := rfl

end CongruentPoints665

#print axioms CongruentPoints665.on_curve
#print axioms CongruentPoints665.indep
#print axioms CongruentPoints665.count
