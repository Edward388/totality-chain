/-
  bsd/CongruentPoints254.lean — T39 goal G325: points for congruent curves in 49601–49800 with Tunnell A = 2B
  (n = 49601, 49611, 49655, 49681, 49706, 49710, 49714, 49715, 49751, 49759, 49774, 49789, 49790, 49793, 49794, 49799), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints254
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (49601, true, 21989627521, 136, 3257980736343615),
   (49611, true, 98283, 1, 26598312),
   (49655, true, 495730225, 38, 10921369577025),
   (49681, true, 1334367841, 119, 41417819263680),
   (49706, true, 734449, 2, 605920425),
   (49710, false, 16854, 1, 6071256),
   (49714, false, 19545687, 1702, 636683046041973),
   (49715, true, 138166525, 39, 1359257485600),
   (49751, true, 3733014274201, 5751, 6474078582816168280),
   (49759, true, 23077559569, 679, 380907057250320),
   (49774, true, 21118482385225, 19168, 48537298705057127355),
   (49789, true, 38733508140625, 17082, 223463413618450375375),
   (49790, true, 5084403025, 94, 361183602008775),
   (49793, true, 1549589280625, 3848, 1696633092592781175),
   (49794, true, 9945097, 14, 6028787899),
   (49799, true, 5301878741628001, 273249, 275200188817662471055940)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 16 := rfl

end CongruentPoints254

#print axioms CongruentPoints254.on_curve
#print axioms CongruentPoints254.indep
#print axioms CongruentPoints254.count
