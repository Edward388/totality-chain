/-
  bsd/CongruentPoints623.lean — T39 goal G820: points for congruent curves in 123401–123600 with Tunnell A = 2B
  (n = 123437, 123441, 123455, 123458, 123465, 123469, 123481, 123510, 123519, 123521, 123559, 123565, 123566, 123574, 123591), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints623
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (123437, true, 8593857, 8, 9917443935),
   (123441, true, 696348, 1, 571881798),
   (123455, true, 5871390625, 218, 17245543175625),
   (123458, true, 1101225668449, 2820, 523426746591538543),
   (123465, true, 1287735, 1, 1454569200),
   (123469, true, 256672441, 42, 2175802797925),
   (123481, true, 235225, 1, 97100880),
   (123510, true, 192246, 1, 64594656),
   (123519, false, 45177, 47, 57994681932),
   (123521, false, 115600, 1, 14797140),
   (123559, true, 81869699164, 27, 23425265884181590),
   (123565, true, 637065, 2, 320816925),
   (123566, false, 555458, 3, 718043824),
   (123574, false, 305762, 3, 591282712),
   (123591, false, 47775, 1, 24913980)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 15 := rfl

end CongruentPoints623

#print axioms CongruentPoints623.on_curve
#print axioms CongruentPoints623.indep
#print axioms CongruentPoints623.count
