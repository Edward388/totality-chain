/-
  bsd/CongruentPoints121.lean — T39 goal G180: points for congruent curves in 23001–23200 with Tunnell A = 2B
  (n = 23001, 23010, 23023, 23042, 23046, 23055, 23069, 23070, 23117, 23135, 23141, 23142, 23165, 23185, 23191, 23199), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints121
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (23001, true, 485809, 4, 221043095),
   (23010, true, 34810, 1, 4873400),
   (23023, true, 23552, 1, 761760),
   (23042, true, 360928905500641, 62850, 6635360494268374800689),
   (23046, true, 1282894, 5, 1298288728),
   (23055, false, 9801, 1, 2065932),
   (23069, false, 186695071, 280, 24580177673967),
   (23070, true, 23805, 1, 905625),
   (23117, true, 1034825201367052225, 3775726, 997880327982176524995816135),
   (23135, false, 3969, 1, 1435896),
   (23141, true, 13796146849, 492, 1480870128513295),
   (23142, true, 94192, 1, 28022120),
   (23165, true, 6375549250225, 5642, 15990130377357040575),
   (23185, true, 986362023772801, 165213, 23761606485332413181276),
   (23191, true, 5067873721, 313, 322489817724360),
   (23199, false, 126852, 7, 402339762)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 16 := rfl

end CongruentPoints121

#print axioms CongruentPoints121.on_curve
#print axioms CongruentPoints121.indep
#print axioms CongruentPoints121.count
