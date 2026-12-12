/-
  bsd/CongruentPoints184.lean — T39 goal G248: points for congruent curves in 35601–35800 with Tunnell A = 2B
  (n = 35615, 35619, 35641, 35646, 35651, 35670, 35689, 35719, 35735, 35742, 35765, 35774, 35795), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints184
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (35615, true, 1809727158121, 7101, 300829727056589344),
   (35619, false, 440067, 91, 195669630612),
   (35641, true, 129669849409, 1743, 25690606570571300),
   (35646, false, 35643, 1, 87309),
   (35651, true, 142373, 1, 52009188),
   (35670, true, 37845, 1, 2459925),
   (35689, true, 14311289, 20, 3821114163),
   (35719, true, 2411809, 8, 1193845455),
   (35735, false, 2223081, 449, 10741479185472),
   (35742, true, 236992, 1, 114052400),
   (35765, true, 11122915, 9, 35815786300),
   (35774, true, 312542, 1, 173579664),
   (35795, true, 4543434025, 242, 271704244497075)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 13 := rfl

end CongruentPoints184

#print axioms CongruentPoints184.on_curve
#print axioms CongruentPoints184.indep
#print axioms CongruentPoints184.count
