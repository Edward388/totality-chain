/-
  bsd/CongruentPoints515.lean — T39 goal G767: points for congruent curves in 101801–102000 with Tunnell A = 2B
  (n = 101814, 101821, 101870, 101873, 101926, 101935, 101959, 101990, 101993), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints515
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (101814, true, 124002, 1, 24925896),
   (101821, true, 4994588, 7, 516939858),
   (101870, true, 139445, 1, 35558475),
   (101873, true, 25837143150625, 2681, 131278092380133230400),
   (101926, true, 3690241, 4, 6359153535),
   (101935, true, 395641, 1, 240456636),
   (101959, true, 3735407, 1, 7216806324),
   (101990, true, 309260, 1, 162361500),
   (101993, true, 4349648107561, 1115, 9067687996549517316)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 9 := rfl

end CongruentPoints515

#print axioms CongruentPoints515.on_curve
#print axioms CongruentPoints515.indep
#print axioms CongruentPoints515.count
