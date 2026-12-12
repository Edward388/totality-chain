/-
  bsd/CongruentPoints1115.lean — T39 goal G896: points for congruent curves in 221801–222000 with Tunnell A = 2B
  (n = 221822, 221847, 221879, 221962, 221990), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1115
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (221822, true, 124885786, 15, 1279329991784),
   (221847, true, 188342980225, 184, 81673008347740735),
   (221879, false, 132496, 1, 64782900),
   (221962, true, 383130279645784225, 266564, 236947113477860674525411215),
   (221990, true, 37027089, 8, 208063577337)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 5 := rfl

end CongruentPoints1115

#print axioms CongruentPoints1115.on_curve
#print axioms CongruentPoints1115.indep
#print axioms CongruentPoints1115.count
