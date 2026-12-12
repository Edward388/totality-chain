/-
  bsd/CongruentPoints265.lean — T39 goal G337: points for congruent curves in 51801–52000 with Tunnell A = 2B
  (n = 51805, 51818, 51846, 51855, 51870, 51881, 51887, 51898, 51906, 51933, 51935, 51946, 51982), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints265
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (51805, true, 2257040499025, 3078, 3309711501646075825),
   (51818, false, 876096, 5, 893204208),
   (51846, true, 56454, 1, 5307840),
   (51855, true, 2811138456025, 5633, 3821564672876566700),
   (51870, true, 409374, 1, 259816032),
   (51881, true, 71054766721, 1050, 11236982788239769),
   (51887, true, 20762721, 20, 2613050769),
   (51898, false, 4802, 1, 3580920),
   (51906, false, 1778498, 9, 5080627504),
   (51933, true, 53067, 1, 2513700),
   (51935, true, 1221025, 1, 1348011600),
   (51946, true, 52022, 1, 641136),
   (51982, false, 5582143, 74, 672408786945)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 13 := rfl

end CongruentPoints265

#print axioms CongruentPoints265.on_curve
#print axioms CongruentPoints265.indep
#print axioms CongruentPoints265.count
