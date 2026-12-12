/-
  bsd/CongruentPoints513.lean — T39 goal G767: points for congruent curves in 101401–101600 with Tunnell A = 2B
  (n = 101409, 101422, 101437, 101465, 101470, 101473, 101535), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints513
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (101409, true, 178074204, 13, 2365270614630),
   (101422, false, 3431875, 7, 6658798425),
   (101437, true, 26194525, 1, 134064111720),
   (101465, true, 2948985, 1, 5061178200),
   (101470, true, 18192914, 13, 25914543312),
   (101473, true, 1100223, 1, 1149121800),
   (101535, true, 281535, 1, 139329000)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 7 := rfl

end CongruentPoints513

#print axioms CongruentPoints513.on_curve
#print axioms CongruentPoints513.indep
#print axioms CongruentPoints513.count
