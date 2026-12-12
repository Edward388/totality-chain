/-
  bsd/CongruentPoints1109.lean — T39 goal G896: points for congruent curves in 220601–220800 with Tunnell A = 2B
  (n = 220605, 220654, 220690, 220715, 220726, 220733, 220762, 220785), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1109
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (220605, false, 1294139, 3, 1712911816),
   (220654, true, 55052046, 1, 408466747920),
   (220690, true, 419690610, 17, 8498068510800),
   (220715, false, 217338275, 111, 39962668753700),
   (220726, false, 9465183, 8, 32262370959),
   (220733, false, 6103467, 7, 22059920940),
   (220762, false, 315291775, 38, 835118888415),
   (220785, true, 439936191, 43, 3439518904836)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 8 := rfl

end CongruentPoints1109

#print axioms CongruentPoints1109.on_curve
#print axioms CongruentPoints1109.indep
#print axioms CongruentPoints1109.count
