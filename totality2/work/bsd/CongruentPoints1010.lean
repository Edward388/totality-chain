/-
  bsd/CongruentPoints1010.lean — T39 goal G886: points for congruent curves in 200801–201000 with Tunnell A = 2B
  (n = 200805, 200830, 200837, 200859, 200887, 200895, 200914, 200937, 200946, 200954, 200974, 200982, 200990), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1010
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (200805, false, 143055, 4, 1213989975),
   (200830, true, 218880, 1, 40720800),
   (200837, false, 184275, 1, 34283340),
   (200859, true, 291597, 1, 114148404),
   (200887, true, 499299025, 49, 2883941425980),
   (200895, true, 972867520, 29, 29883450003400),
   (200914, true, 3878386, 1, 7627689840),
   (200937, true, 28603113, 1, 152971045920),
   (200946, true, 3996697, 2, 7826841379),
   (200954, true, 2024998, 1, 2867397168),
   (200974, true, 1188882, 1, 1277651856),
   (200982, false, 1643607426, 125, 108483844127832),
   (200990, true, 35997309, 13, 71502654777)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 13 := rfl

end CongruentPoints1010

#print axioms CongruentPoints1010.on_curve
#print axioms CongruentPoints1010.indep
#print axioms CongruentPoints1010.count
