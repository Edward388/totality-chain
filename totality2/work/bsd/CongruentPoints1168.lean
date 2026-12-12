/-
  bsd/CongruentPoints1168.lean — T39 goal G902: points for congruent curves in 232401–232600 with Tunnell A = 2B
  (n = 232410, 232415, 232426, 232430, 232471, 232526, 232546, 232574, 232590), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1168
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (232410, false, 29274135, 38, 1808862108075),
   (232415, true, 13545215, 1, 49844232600),
   (232426, true, 2904974604, 73, 141626725547580),
   (232430, false, 188771, 1, 58918167),
   (232471, true, 5578256863177441, 95639, 385170782614983777021300),
   (232526, false, 28322, 11, 4734985248),
   (232546, false, 227138, 1, 23762544),
   (232574, true, 526338, 1, 342552672),
   (232590, false, 179574, 1, 62641224)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 9 := rfl

end CongruentPoints1168

#print axioms CongruentPoints1168.on_curve
#print axioms CongruentPoints1168.indep
#print axioms CongruentPoints1168.count
