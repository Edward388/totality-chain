/-
  bsd/CongruentPoints1110.lean — T39 goal G896: points for congruent curves in 220801–221000 with Tunnell A = 2B
  (n = 220837, 220865, 220881, 220915, 220921, 220922, 220935, 220945, 220961, 220971, 220979, 220985), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1110
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (220837, true, 970225, 2, 395269665),
   (220865, true, 373836319865, 1138, 147174254440441275),
   (220881, true, 266603367, 29, 3122458634304),
   (220915, true, 1085365, 1, 1107072300),
   (220921, true, 2101764025, 69, 83421758342260),
   (220922, true, 32365073, 4, 183024487815),
   (220935, false, 145119, 1, 63462204),
   (220945, true, 30698328592078225, 203952, 5131935552899951320836025),
   (220961, true, 3553225, 1, 6684865980),
   (220971, false, 4938267, 7, 21413033928),
   (220979, true, 248688642118225, 33108, 888397658347182771545),
   (220985, true, 30507862225, 106, 5310977713508175)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 12 := rfl

end CongruentPoints1110

#print axioms CongruentPoints1110.on_curve
#print axioms CongruentPoints1110.indep
#print axioms CongruentPoints1110.count
