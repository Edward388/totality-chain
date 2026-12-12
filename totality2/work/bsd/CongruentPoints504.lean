/-
  bsd/CongruentPoints504.lean — T39 goal G765: points for congruent curves in 99601–99800 with Tunnell A = 2B
  (n = 99610, 99619, 99626, 99638, 99642, 99645, 99665, 99669, 99671, 99673, 99677, 99695, 99699, 99717, 99726, 99734, 99735, 99743, 99781, 99799), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints504
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (99610, true, 28349006, 13, 121447141704),
   (99619, false, 2022084, 5, 2067356214),
   (99626, false, 206386922, 47, 1097572863072),
   (99638, true, 2975294, 5, 2806638072),
   (99642, true, 126150, 1, 27478080),
   (99645, true, 900601, 2, 766411451),
   (99665, true, 28867975, 9, 148916271700),
   (99669, false, 28227, 1, 16059708),
   (99671, true, 146683638049, 550, 54979226610355593),
   (99673, true, 3553225, 3, 6480863740),
   (99677, true, 19744988, 13, 45769818990),
   (99695, true, 15357596941129, 3127, 60063165266659681908),
   (99699, false, 1076569007, 112, 20882415099097),
   (99717, false, 2316324, 5, 1402603326),
   (99726, false, 1498662, 19, 44034272568),
   (99734, false, 1505927, 42, 215887684013),
   (99735, true, 124183645609, 264, 43693333869019627),
   (99743, false, 60543, 1, 19503960),
   (99781, true, 51586777, 18, 288731190869),
   (99799, true, 3845521, 2, 7500324945)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 20 := rfl

end CongruentPoints504

#print axioms CongruentPoints504.on_curve
#print axioms CongruentPoints504.indep
#print axioms CongruentPoints504.count
