/-
  bsd/CongruentPoints395.lean — T39 goal G602: points for congruent curves in 77801–78000 with Tunnell A = 2B
  (n = 77807, 77891, 77894, 77898, 77901, 77945, 77961, 77982), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints395
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (77807, true, 42056846265625, 14223, 252922773978009390500),
   (77891, true, 221462737, 24, 3227386725991),
   (77894, false, 21250, 1, 10924200),
   (77898, true, 80802, 1, 6102360),
   (77901, true, 27998061, 17, 88071263280),
   (77945, true, 2042159, 1, 2916203052),
   (77961, true, 155844039, 7, 1944933606720),
   (77982, true, 2021218, 1, 2871416960)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 8 := rfl

end CongruentPoints395

#print axioms CongruentPoints395.on_curve
#print axioms CongruentPoints395.indep
#print axioms CongruentPoints395.count
