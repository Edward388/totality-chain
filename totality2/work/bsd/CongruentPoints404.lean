/-
  bsd/CongruentPoints404.lean — T39 goal G616: points for congruent curves in 79601–79800 with Tunnell A = 2B
  (n = 79629, 79657, 79661, 79662, 79679, 79710, 79715, 79727, 79745, 79778, 79779), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints404
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (79629, false, 24822531, 233, 21537682731000),
   (79657, true, 2025558488502025, 119784, 75263866704465134611355),
   (79661, true, 37519813, 7, 228574575732),
   (79662, false, 27263478, 41, 684568530360),
   (79679, true, 3433609, 2, 6335008605),
   (79710, true, 2747760, 1, 4552871400),
   (79715, true, 301725, 1, 159847200),
   (79727, true, 198526927068, 271, 88417892846007030),
   (79745, false, 22500, 1, 11475750),
   (79778, true, 108578, 1, 24269280),
   (79779, true, 743932, 3, 167902714)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 11 := rfl

end CongruentPoints404

#print axioms CongruentPoints404.on_curve
#print axioms CongruentPoints404.indep
#print axioms CongruentPoints404.count
