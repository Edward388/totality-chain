/-
  bsd/CongruentPoints804.lean — T39 goal G856: points for congruent curves in 159601–159800 with Tunnell A = 2B
  (n = 159635, 159645, 159654, 159666, 159670, 159679, 159681, 159699, 159770, 159774, 159783), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints804
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (159635, true, 143162104715, 803, 37647037839957000),
   (159645, true, 15012375625, 204, 1649459224109125),
   (159654, false, 138338, 1, 29643256),
   (159666, true, 9287616, 7, 15253196400),
   (159670, false, 204020, 89, 571267746300),
   (159679, true, 14207924809, 189, 1551076470658000),
   (159681, false, 173417, 23, 35176597948),
   (159699, true, 183027, 1, 38253384),
   (159770, false, 43348894720, 1331, 58235294425560000),
   (159774, false, 94178, 1, 39608576),
   (159783, true, 1816137410376030625, 820529, 2443204526545389824920675700)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 11 := rfl

end CongruentPoints804

#print axioms CongruentPoints804.on_curve
#print axioms CongruentPoints804.indep
#print axioms CongruentPoints804.count
