/-
  bsd/CongruentPoints368.lean — T39 goal G533: points for congruent curves in 72401–72600 with Tunnell A = 2B
  (n = 72410, 72417, 72418, 72449, 72481, 72494, 72534, 72542, 72562, 72570, 72571, 72590), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints368
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (72410, false, 24336, 1, 10638888),
   (72417, true, 64870862520025, 23383, 413870664866712709420),
   (72418, false, 21218, 1, 10085760),
   (72449, false, 1628176, 25, 57740713668),
   (72481, false, 43681, 1, 12088560),
   (72494, false, 59258150, 53, 1499733062520),
   (72534, false, 363, 1, 1381941),
   (72542, true, 4973858, 7, 7759218480),
   (72562, true, 3960238, 1, 7879687920),
   (72570, true, 174951756, 43, 1484915525604),
   (72571, true, 1397608662025, 3762, 1120562005999105315),
   (72590, false, 18007199, 24, 160130336401)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 12 := rfl

end CongruentPoints368

#print axioms CongruentPoints368.on_curve
#print axioms CongruentPoints368.indep
#print axioms CongruentPoints368.count
