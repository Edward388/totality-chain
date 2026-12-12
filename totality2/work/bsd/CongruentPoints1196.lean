/-
  bsd/CongruentPoints1196.lean — T39 goal G905: points for congruent curves in 238001–238200 with Tunnell A = 2B
  (n = 238049, 238051, 238062, 238063, 238097, 238098, 238102, 238119, 238142, 238153, 238195), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1196
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (238049, false, 16960304528, 1479, 67778046158031404),
   (238051, false, 465055723, 107, 57912683196984),
   (238062, false, 363, 1, 4535685),
   (238063, true, 399375, 1, 202648200),
   (238097, true, 7431103260025, 1428, 20213940555035050445),
   (238098, false, 171794126, 65, 12991505535568),
   (238102, true, 98443033798, 549, 21142924222947760),
   (238119, true, 3768849, 2, 7079154705),
   (238142, true, 793600, 1, 674391360),
   (238153, false, 1147041, 5, 6257090448),
   (238195, true, 534645, 1, 349988100)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 11 := rfl

end CongruentPoints1196

#print axioms CongruentPoints1196.on_curve
#print axioms CongruentPoints1196.indep
#print axioms CongruentPoints1196.count
