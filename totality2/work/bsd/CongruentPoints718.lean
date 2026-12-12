/-
  bsd/CongruentPoints718.lean — T39 goal G843: points for congruent curves in 142401–142600 with Tunnell A = 2B
  (n = 142409, 142413, 142415, 142449, 142462, 142471, 142485, 142489, 142499, 142511, 142519, 142530, 142566, 142593), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints718
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (142409, false, 59177, 1, 31510248),
   (142413, true, 2938182025, 134, 78434584643555),
   (142415, false, 44100, 1, 28437150),
   (142449, true, 21889663, 11, 63129788092),
   (142462, true, 3397238, 1, 6256144440),
   (142471, false, 112896, 1, 29200080),
   (142485, true, 2928738465, 44, 157792337687025),
   (142489, false, 1217374784, 315, 491471912266264),
   (142499, false, 42602623, 1124, 1175066909436609),
   (142511, true, 113136775191, 725, 28518763537070136),
   (142519, false, 43681, 1, 28352940),
   (142530, false, 60736807755, 1133, 42534261666681525),
   (142566, true, 142578, 1, 698472),
   (142593, true, 558805586089, 1960, 82550737417971563)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 14 := rfl

end CongruentPoints718

#print axioms CongruentPoints718.on_curve
#print axioms CongruentPoints718.indep
#print axioms CongruentPoints718.count
