/-
  bsd/CongruentPoints628.lean — T39 goal G821: points for congruent curves in 124401–124600 with Tunnell A = 2B
  (n = 124410, 124430, 124439, 124501, 124530, 124571, 124574), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints628
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (124410, true, 637065, 2, 317470725),
   (124430, true, 129605, 1, 13053075),
   (124439, false, 94864, 1, 24804780),
   (124501, true, 5841596497, 114, 429006943974961),
   (124530, false, 14466900, 17, 125339652900),
   (124571, false, 65403, 1, 27113736),
   (124574, true, 26134885348441, 12996, 79255780238018413475)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 7 := rfl

end CongruentPoints628

#print axioms CongruentPoints628.on_curve
#print axioms CongruentPoints628.indep
#print axioms CongruentPoints628.count
