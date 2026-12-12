/-
  bsd/CongruentPoints146.lean — T39 goal G206: points for congruent curves in 28001–28200 with Tunnell A = 2B
  (n = 28005, 28006, 28007, 28010, 28014, 28015, 28065, 28067, 28070, 28074, 28085, 28093, 28101, 28165, 28182, 28186), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints146
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (28005, false, 218405, 3, 58791700),
   (28006, true, 450604, 3, 250728940),
   (28007, true, 10063207, 1, 31922943360),
   (28010, false, 19600, 1, 2801400),
   (28014, true, 3754842, 11, 3129805224),
   (28015, true, 42603024025, 1041, 6169159038293900),
   (28065, true, 39676079865, 682, 7463040089710725),
   (28067, true, 3610477, 9, 5329529920),
   (28070, false, 16820, 1, 2914500),
   (28074, true, 74892, 1, 19000764),
   (28085, false, 56644, 169, 190908292554),
   (28093, true, 917771574615025, 138546, 22498198675586997935455),
   (28101, true, 100572, 1, 30624174),
   (28165, true, 2179971, 5, 3046146144),
   (28182, true, 4219614, 5, 8546124888),
   (28186, true, 189145009, 38, 2540372948535)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 16 := rfl

end CongruentPoints146

#print axioms CongruentPoints146.on_curve
#print axioms CongruentPoints146.indep
#print axioms CongruentPoints146.count
