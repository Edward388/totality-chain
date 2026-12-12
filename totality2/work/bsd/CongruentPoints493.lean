/-
  bsd/CongruentPoints493.lean — T39 goal G748: points for congruent curves in 97401–97600 with Tunnell A = 2B
  (n = 97417, 97422, 97433, 97435, 97439, 97455, 97458, 97482, 97485, 97495, 97545, 97546, 97553, 97554, 97555, 97585), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints493
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (97417, true, 71882153377, 738, 13002394945478345),
   (97422, true, 99372, 1, 6175260),
   (97433, true, 30152586025, 89, 5234130457034520),
   (97435, true, 47073065, 2, 322956350925),
   (97439, true, 2590413504171025, 117046, 112988284478277224819985),
   (97455, true, 2742352560025, 2479, 4431727927986877700),
   (97458, false, 453640650, 349, 252642823178040),
   (97482, true, 979462, 3, 430963280),
   (97485, true, 153939, 1, 46743912),
   (97495, true, 52296226581769, 22402, 133533069694770467997),
   (97545, true, 100905, 1, 8202600),
   (97546, true, 485809, 2, 201729225),
   (97553, false, 11025, 1, 10177440),
   (97554, true, 453409053, 23, 9591882811497),
   (97555, false, 19384805, 47, 944956376100),
   (97585, false, 3364, 1, 5656566)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 16 := rfl

end CongruentPoints493

#print axioms CongruentPoints493.on_curve
#print axioms CongruentPoints493.indep
#print axioms CongruentPoints493.count
