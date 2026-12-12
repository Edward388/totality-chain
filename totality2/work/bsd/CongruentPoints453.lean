/-
  bsd/CongruentPoints453.lean — T39 goal G690: points for congruent curves in 89401–89600 with Tunnell A = 2B
  (n = 89414, 89429, 89434, 89445, 89466, 89471, 89490, 89511, 89522, 89545, 89551, 89565), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints453
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (89414, true, 556368301801, 372, 414893030627958155),
   (89429, true, 22710791401, 462, 1854449839126765),
   (89434, true, 19036153, 6, 81859024493),
   (89445, false, 51005, 1, 16594300),
   (89466, false, 3459600, 17, 47659103640),
   (89471, true, 13664592799225, 12338, 4085014820908551045),
   (89490, false, 7290, 7, 374398200),
   (89511, false, 18225, 1, 11830860),
   (89522, false, 295936, 5, 1206808512),
   (89545, true, 2858506225, 178, 18649478717025),
   (89551, false, 19126863, 32, 392223355671),
   (89565, true, 69879915, 17, 542603445300)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 12 := rfl

end CongruentPoints453

#print axioms CongruentPoints453.on_curve
#print axioms CongruentPoints453.indep
#print axioms CongruentPoints453.count
