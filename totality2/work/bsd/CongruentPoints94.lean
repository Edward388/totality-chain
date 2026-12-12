/-
  bsd/CongruentPoints94.lean — T39 goal G148: points for congruent curves in 17601–17800 with Tunnell A = 2B
  (n = 17630, 17639, 17641, 17646, 17654, 17670, 17710, 17731, 17741, 17751, 17753, 17754, 17765, 17777, 17782, 17790, 17794, 17799), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints94
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (17630, true, 19350, 1, 1109400),
   (17639, true, 50428475892601, 44321, 260189279977939098360),
   (17641, true, 80063, 1, 22097388),
   (17646, true, 53380306, 55, 2566685296),
   (17654, true, 131404, 1, 47201700),
   (17670, true, 3488430, 13, 3367920600),
   (17710, true, 23276, 1, 2304324),
   (17731, true, 457436, 5, 76384434),
   (17741, false, 9242948, 27, 27502714954),
   (17751, true, 3841297, 8, 7191853831),
   (17753, false, 41984, 5, 90531936),
   (17754, true, 6830934, 5, 17815639248),
   (17765, true, 57475, 1, 13104300),
   (17777, true, 36679847719321, 45290, 24070046663321180619),
   (17782, true, 280395025, 118, 2203562444505),
   (17790, true, 1109760, 7, 723506400),
   (17794, true, 33282, 1, 5131104),
   (17799, true, 250117013689, 2070, 119130635702663387)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 18 := rfl

end CongruentPoints94

#print axioms CongruentPoints94.on_curve
#print axioms CongruentPoints94.indep
#print axioms CongruentPoints94.count
