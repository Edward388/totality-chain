/-
  bsd/CongruentPoints143.lean — T39 goal G203: points for congruent curves in 27401–27600 with Tunnell A = 2B
  (n = 27401, 27419, 27430, 27451, 27454, 27470, 27503, 27510, 27555, 27559, 27565, 27574, 27599), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints143
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (27401, true, 474721, 2, 318245655),
   (27419, true, 43097652683710302001, 4002614, 282916231751425114297050034305),
   (27430, true, 5787730, 7, 13543288200),
   (27451, true, 812374777791721, 64236, 22928282467183300047605),
   (27454, false, 413343, 4, 95577489),
   (27470, false, 19220, 3, 34171300),
   (27503, true, 21133309129, 860, 833224121370117),
   (27510, true, 63525, 1, 14431725),
   (27555, true, 1255005, 1, 1405605600),
   (27559, true, 395641, 1, 248253720),
   (27565, true, 16522461, 19, 53613550116),
   (27574, false, 216482, 3, 56453768),
   (27599, true, 2136242404921, 5635, 2847485069122168656)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 13 := rfl

end CongruentPoints143

#print axioms CongruentPoints143.on_curve
#print axioms CongruentPoints143.indep
#print axioms CongruentPoints143.count
