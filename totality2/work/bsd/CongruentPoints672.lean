/-
  bsd/CongruentPoints672.lean — T39 goal G837: points for congruent curves in 133201–133400 with Tunnell A = 2B
  (n = 133219, 133226, 133255, 133278, 133297, 133301, 133315, 133331, 133334, 133369, 133399), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints672
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (133219, true, 2963846575873396591849, 1361350, 161355426755797121723535945759507),
   (133226, false, 25578, 1, 20910624),
   (133255, true, 13274957089, 278, 965115579448713),
   (133278, false, 60710838986, 825, 16607366806361912),
   (133297, false, 26520017, 33, 734959911320),
   (133301, true, 15527833587, 127, 1916296924478244),
   (133315, true, 16237900315, 237, 1836010548499400),
   (133331, true, 21513383937, 316, 2478605563341951),
   (133334, true, 1470604909225, 1944, 1675427079261709205),
   (133369, true, 4540943640601, 5835, 63989772126500276),
   (133399, true, 29750000, 11, 136306705500)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 11 := rfl

end CongruentPoints672

#print axioms CongruentPoints672.on_curve
#print axioms CongruentPoints672.indep
#print axioms CongruentPoints672.count
