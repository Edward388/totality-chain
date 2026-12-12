/-
  bsd/CongruentPoints166.lean — T39 goal G228: points for congruent curves in 32001–32200 with Tunnell A = 2B
  (n = 32006, 32010, 32021, 32038, 32039, 32045, 32081, 32097, 32119, 32154, 32155, 32181, 32190, 32194), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints166
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (32006, true, 103194, 1, 31515120),
   (32010, true, 35574, 1, 2927232),
   (32021, false, 3168644, 15, 11517986746),
   (32038, true, 12366668, 19, 15396501660),
   (32039, true, 32761, 1, 1238040),
   (32045, false, 763876, 5, 211021182),
   (32081, true, 38067568, 9, 234324931148),
   (32097, true, 93799225, 46, 626578445285),
   (32119, true, 616082041, 119, 10314319886520),
   (32154, true, 977202, 1, 965475576),
   (32155, true, 255025, 2, 111208575),
   (32181, false, 122451, 23, 5956966260),
   (32190, true, 3170826, 5, 5461357176),
   (32194, false, 28322, 1, 2576112)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 14 := rfl

end CongruentPoints166

#print axioms CongruentPoints166.on_curve
#print axioms CongruentPoints166.indep
#print axioms CongruentPoints166.count
