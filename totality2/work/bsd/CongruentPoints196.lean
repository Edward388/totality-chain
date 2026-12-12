/-
  bsd/CongruentPoints196.lean — T39 goal G261: points for congruent curves in 38001–38200 with Tunnell A = 2B
  (n = 38014, 38022, 38049, 38066, 38077, 38081, 38086, 38090, 38110, 38111, 38114, 38135, 38157, 38165, 38181, 38190, 38199), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints196
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (38014, true, 17410412, 17, 56357503644),
   (38022, true, 20646150, 23, 21168992880),
   (38049, true, 1329409, 4, 1362644225),
   (38066, true, 216832, 1, 99400224),
   (38077, true, 1322893, 3, 1469613860),
   (38081, true, 11643633, 7, 39217787232),
   (38086, true, 117400113769, 1336, 32795869881073845),
   (38090, true, 2146225, 6, 2418795575),
   (38110, true, 18727292110, 123, 2561571910723600),
   (38111, true, 2007889, 7, 1045405920),
   (38114, true, 166617, 2, 27437949),
   (38135, true, 1405808640, 71, 52214405390400),
   (38157, false, 498525, 7, 1272329640),
   (38165, false, 33124, 1, 3450174),
   (38181, true, 1861706539, 87, 79354275945560),
   (38190, true, 13089100, 3, 47338543700),
   (38199, true, 86751, 1, 22940820)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 17 := rfl

end CongruentPoints196

#print axioms CongruentPoints196.on_curve
#print axioms CongruentPoints196.indep
#print axioms CongruentPoints196.count
