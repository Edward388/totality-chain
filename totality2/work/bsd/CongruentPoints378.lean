/-
  bsd/CongruentPoints378.lean — T39 goal G564: points for congruent curves in 74401–74600 with Tunnell A = 2B
  (n = 74410, 74445, 74451, 74465, 74477, 74490, 74491, 74497, 74535, 74555, 74591), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints378
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (74410, false, 18515, 3, 91089775),
   (74445, true, 183555918054961, 5742, 2486644811162835313409),
   (74451, true, 9795747, 11, 12041580564),
   (74465, true, 1974025, 1, 2771531100),
   (74477, true, 792141025, 102, 4631660281495),
   (74490, true, 82810, 1, 10410400),
   (74491, false, 3825936, 61, 542114407380),
   (74497, true, 25068528, 7, 124176497220),
   (74535, true, 103335, 1, 23007600),
   (74555, true, 112995, 1, 28541700),
   (74591, false, 1572516, 5, 1256867898)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 11 := rfl

end CongruentPoints378

#print axioms CongruentPoints378.on_curve
#print axioms CongruentPoints378.indep
#print axioms CongruentPoints378.count
