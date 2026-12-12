/-
  bsd/CongruentPoints413.lean — T39 goal G628: points for congruent curves in 81401–81600 with Tunnell A = 2B
  (n = 81401, 81403, 81426, 81434, 81437, 81445, 81469, 81481, 81489, 81490, 81510, 81534, 81535, 81543, 81590), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints413
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (81401, true, 4999762681, 241, 114998297725080),
   (81403, true, 6640732, 9, 2034320750),
   (81426, true, 40428009, 4, 256919997195),
   (81434, true, 244328524, 17, 3801343710780),
   (81437, true, 99868316, 35, 46400116386),
   (81445, false, 194724971, 57, 2500258172608),
   (81469, false, 987908, 21, 35696446246),
   (81481, true, 173417, 1, 63748776),
   (81489, true, 68916303, 29, 60315261732),
   (81490, true, 25798329, 14, 102902212083),
   (81510, true, 481650, 1, 329448600),
   (81534, true, 193548, 1, 77225652),
   (81535, false, 42849, 1, 14359176),
   (81543, true, 2041116, 5, 145462086),
   (81590, false, 20913156959, 1020, 11897343847104911)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 15 := rfl

end CongruentPoints413

#print axioms CongruentPoints413.on_curve
#print axioms CongruentPoints413.indep
#print axioms CongruentPoints413.count
