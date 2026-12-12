/-
  bsd/CongruentPoints1080.lean — T39 goal G893: points for congruent curves in 214801–215000 with Tunnell A = 2B
  (n = 214805, 214814, 214823, 214890, 214915, 214935, 214971), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1080
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (214805, true, 38779455625, 278, 6901521223963875),
   (214814, false, 202502, 1, 32256072),
   (214823, false, 19600, 1, 29949780),
   (214890, true, 25553385, 8, 108869035275),
   (214915, true, 8086952558425225, 193632, 61606118281735829973925),
   (214935, true, 326025, 1, 139973400),
   (214971, true, 12026979, 5, 37313642808)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 7 := rfl

end CongruentPoints1080

#print axioms CongruentPoints1080.on_curve
#print axioms CongruentPoints1080.indep
#print axioms CongruentPoints1080.count
