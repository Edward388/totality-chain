/-
  bsd/CongruentPoints1125.lean — T39 goal G897: points for congruent curves in 223801–224000 with Tunnell A = 2B
  (n = 223871, 223879, 223886, 223905, 223934, 223935, 223958, 223959, 223961, 223986, 223995, 223998), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1125
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (223871, true, 233202616366729, 30070, 1768236003425803916067),
   (223879, true, 71991865969, 567, 422587667768860),
   (223886, false, 88457642, 27, 1290044587832),
   (223905, true, 183988255, 19, 2241926562700),
   (223934, false, 35489279, 60, 4797885631231),
   (223935, false, 159135, 1, 62850600),
   (223958, false, 4987426, 5, 5682227832),
   (223959, true, 23215633514433529, 87062, 3527821967691065090712965),
   (223961, true, 2449792740335161, 87560, 86485452115291066288659),
   (223986, true, 889350, 1, 811669320),
   (223995, true, 37104547755, 133, 7106410674900900),
   (223998, true, 10385444281, 160, 882408938996179)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 12 := rfl

end CongruentPoints1125

#print axioms CongruentPoints1125.on_curve
#print axioms CongruentPoints1125.indep
#print axioms CongruentPoints1125.count
