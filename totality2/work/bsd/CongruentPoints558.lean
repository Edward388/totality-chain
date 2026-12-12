/-
  bsd/CongruentPoints558.lean — T39 goal G782: points for congruent curves in 110401–110600 with Tunnell A = 2B
  (n = 110405, 110409, 110415, 110455, 110462, 110465, 110505, 110506, 110510, 110523, 110535, 110546, 110589, 110599), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints558
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (110405, true, 27468764, 11, 125793204738),
   (110409, true, 3751969, 5, 4922583328),
   (110415, true, 583691416009, 517, 445368097324949552),
   (110455, true, 67696234225, 478, 16343809948511775),
   (110462, false, 2523851, 5, 1780674357),
   (110465, false, 105625, 1, 10510500),
   (110505, true, 194775, 1, 70786800),
   (110506, true, 1667138, 1, 2147836152),
   (110510, true, 426229760, 41, 7919908972800),
   (110523, true, 8593648, 1, 25190130700),
   (110535, false, 88209, 1, 19783764),
   (110546, false, 29954959, 40, 954065230839),
   (110589, true, 111747, 1, 5363856),
   (110599, false, 2196324, 5, 2489251674)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 14 := rfl

end CongruentPoints558

#print axioms CongruentPoints558.on_curve
#print axioms CongruentPoints558.indep
#print axioms CongruentPoints558.count
