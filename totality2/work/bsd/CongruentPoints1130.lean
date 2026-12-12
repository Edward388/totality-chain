/-
  bsd/CongruentPoints1130.lean — T39 goal G898: points for congruent curves in 224801–225000 with Tunnell A = 2B
  (n = 224845, 224885, 224913, 224934, 224978, 224983, 224985), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1130
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (224845, true, 7679630497813890625, 5183958, 13135288321841020669229674375),
   (224885, false, 23557124, 63, 4330633307174),
   (224913, true, 284589916, 5, 4800035818214),
   (224934, false, 57600, 1, 52184160),
   (224978, true, 3965913, 2, 7691941635),
   (224983, true, 364664804268780625, 136582, 220197309716816970015644175),
   (224985, true, 1809025, 1, 2414248100)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 7 := rfl

end CongruentPoints1130

#print axioms CongruentPoints1130.on_curve
#print axioms CongruentPoints1130.indep
#print axioms CongruentPoints1130.count
