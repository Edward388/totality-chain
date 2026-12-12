/-
  bsd/CongruentPoints89.lean — T39 goal G143: points for congruent curves in 16601–16800 with Tunnell A = 2B
  (n = 16610, 16629, 16639, 16645, 16646, 16647, 16653, 16666, 16673, 16674, 16687, 16694, 16705, 16710, 16714, 16761, 16771, 16786, 16790, 16791), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints89
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (16610, true, 80190, 1, 22215600),
   (16629, true, 24843, 1, 2909088),
   (16639, false, 2527, 1, 826728),
   (16645, true, 413587915333321, 148960, 3785331230215903060869),
   (16646, true, 3379138, 11, 4987607688),
   (16647, true, 2031616, 5, 2834350336),
   (16653, true, 4010597500, 457, 126479047344650),
   (16666, false, 9391226, 31, 39758169360),
   (16673, true, 3256414225, 281, 169963839516240),
   (16674, true, 28812, 1, 3988404),
   (16687, true, 3690891164817025, 14658, 224231516329515062628455),
   (16694, false, 28322, 19, 1014202728),
   (16705, true, 1651225, 7, 1842767100),
   (16710, true, 63604960710, 937, 15608641709653200),
   (16714, true, 112201082, 53, 1079438523744),
   (16761, true, 124014639, 43, 1337232135960),
   (16771, true, 139589404, 75, 1215590116958),
   (16786, false, 52983, 2, 9493701),
   (16790, true, 9356446, 21, 17496429544),
   (16791, false, 4761, 5, 28962612)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 20 := rfl

end CongruentPoints89

#print axioms CongruentPoints89.on_curve
#print axioms CongruentPoints89.indep
#print axioms CongruentPoints89.count
