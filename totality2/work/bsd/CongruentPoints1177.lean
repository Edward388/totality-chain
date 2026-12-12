/-
  bsd/CongruentPoints1177.lean — T39 goal G903: points for congruent curves in 234201–234400 with Tunnell A = 2B
  (n = 234210, 234213, 234233, 234255, 234274, 234366, 234390, 234391), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1177
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (234210, false, 166410, 7, 4681074600),
   (234213, true, 45827677, 11, 243803241640),
   (234233, true, 387976279977, 1091, 168055087965104340),
   (234255, true, 235225, 1, 10349900),
   (234274, true, 2766182797707169, 81962, 119644423757306734583505),
   (234366, false, 767042331, 245, 389036112607197),
   (234390, true, 302016, 1, 104669136),
   (234391, true, 13226612459281, 4579, 44659259345443874040)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 8 := rfl

end CongruentPoints1177

#print axioms CongruentPoints1177.on_curve
#print axioms CongruentPoints1177.indep
#print axioms CongruentPoints1177.count
