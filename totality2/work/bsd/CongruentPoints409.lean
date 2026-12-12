/-
  bsd/CongruentPoints409.lean — T39 goal G623: points for congruent curves in 80601–80800 with Tunnell A = 2B
  (n = 80619, 80646, 80674, 80699, 80710, 80727, 80735, 80738, 80787, 80790), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints409
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (80619, true, 84408093, 19, 727935394032),
   (80646, false, 223494, 31, 36638471520),
   (80674, true, 381467009, 46, 6662866265055),
   (80699, false, 25385828, 21, 125666683246),
   (80710, true, 117740, 1, 29414700),
   (80727, false, 47856911, 40, 829938106313),
   (80735, true, 143672453660, 1267, 23503123059585450),
   (80738, true, 195938, 1, 79026240),
   (80787, false, 15987, 1, 10012680),
   (80790, true, 936787174405852225, 863506, 904818765040074624222447425)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints409

#print axioms CongruentPoints409.on_curve
#print axioms CongruentPoints409.indep
#print axioms CongruentPoints409.count
