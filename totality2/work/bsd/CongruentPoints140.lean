/-
  bsd/CongruentPoints140.lean — T39 goal G200: points for congruent curves in 26801–27000 with Tunnell A = 2B
  (n = 26815, 26818, 26826, 26845, 26866, 26869, 26890, 26921, 26943, 26945, 26970, 26989), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints140
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (26815, true, 279775, 3, 74861900),
   (26818, false, 566766, 5, 269637648),
   (26826, true, 46818, 1, 8302392),
   (26845, true, 316771, 3, 115304644),
   (26866, true, 44541, 1, 7497735),
   (26869, false, 8100, 1, 2305710),
   (26890, false, 1288810, 7, 311037600),
   (26921, true, 462637081, 119, 5637576868440),
   (26943, true, 11522623, 19, 20971173860),
   (26945, false, 104329, 109, 103403129544),
   (26970, false, 799350, 11, 2828779200),
   (26989, true, 95977953, 28, 917145251793)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 12 := rfl

end CongruentPoints140

#print axioms CongruentPoints140.on_curve
#print axioms CongruentPoints140.indep
#print axioms CongruentPoints140.count
