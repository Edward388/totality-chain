/-
  bsd/CongruentPoints559.lean — T39 goal G782: points for congruent curves in 110601–110800 with Tunnell A = 2B
  (n = 110629, 110630, 110635, 110649, 110670, 110685, 110689, 110701, 110741, 110751, 110770), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints559
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (110629, true, 7541839519375225, 252798, 228040063233174745213445),
   (110630, true, 889850, 1, 832899600),
   (110635, true, 1413721, 2, 1596435819),
   (110649, true, 1359897, 2, 1499497461),
   (110670, true, 504525, 1, 349635825),
   (110685, true, 3475509, 5, 3920374152),
   (110689, false, 4342689599, 780, 4428617659135649),
   (110701, false, 2133776059, 697, 2482272259651260),
   (110741, true, 505161, 2, 172596675),
   (110751, true, 255873, 1, 116678088),
   (110770, false, 4864475, 37, 334287416925)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 11 := rfl

end CongruentPoints559

#print axioms CongruentPoints559.on_curve
#print axioms CongruentPoints559.indep
#print axioms CongruentPoints559.count
