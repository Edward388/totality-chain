/-
  bsd/CongruentPoints302.lean — T39 goal G376: points for congruent curves in 59201–59400 with Tunnell A = 2B
  (n = 59215, 59223, 59254, 59262, 59285, 59286, 59287, 59293, 59299, 59321, 59334, 59335, 59369, 59370, 59386, 59394), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints302
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (59215, true, 50010679615, 903, 2913046445740600),
   (59223, false, 4695033, 11, 11730384540),
   (59254, false, 93298347, 41, 336930987093),
   (59262, true, 159442668, 19, 1995086778300),
   (59285, false, 33901151, 24, 23871267343),
   (59286, true, 295225, 2, 95543245),
   (59287, true, 512764367778601, 15010, 11607250411356951557901),
   (59293, true, 207632146045557025, 1461438, 74976092908556338566380105),
   (59299, true, 528809659249, 2340, 303520219674466807),
   (59321, false, 2999824, 37, 140560503300),
   (59334, true, 67518, 1, 8372232),
   (59335, true, 820536025, 117, 3334495129100),
   (59369, true, 1776538201, 73, 73682351174040),
   (59370, false, 3580060475, 1043, 3858447614515325),
   (59386, false, 38929823, 72, 1905416356591),
   (59394, true, 15472137, 2, 60851914821)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 16 := rfl

end CongruentPoints302

#print axioms CongruentPoints302.on_curve
#print axioms CongruentPoints302.indep
#print axioms CongruentPoints302.count
