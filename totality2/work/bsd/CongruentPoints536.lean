/-
  bsd/CongruentPoints536.lean — T39 goal G780: points for congruent curves in 106001–106200 with Tunnell A = 2B
  (n = 106027, 106030, 106035, 106045, 106079, 106091, 106114, 106190, 106194), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints536
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (106027, true, 4647560725, 97, 309452943971760),
   (106030, true, 37342260374, 205, 7164514665963432),
   (106035, true, 5130882257051329, 27690, 367479862755900659730233),
   (106045, false, 4427405, 7, 5723350200),
   (106079, true, 176183598855889, 18972, 2282982026184184696345),
   (106091, true, 5351917, 7, 2943631356),
   (106114, false, 94864, 1, 14645400),
   (106190, true, 823690, 1, 741321000),
   (106194, true, 7946994, 1, 22400904240)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 9 := rfl

end CongruentPoints536

#print axioms CongruentPoints536.on_curve
#print axioms CongruentPoints536.indep
#print axioms CongruentPoints536.count
