/-
  bsd/CongruentPoints1086.lean — T39 goal G894: points for congruent curves in 216001–216200 with Tunnell A = 2B
  (n = 216001, 216006, 216015, 216031, 216039, 216077, 216086, 216111, 216114, 216145, 216161, 216165, 216169, 216199), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1086
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (216001, true, 2709852227050081, 78960, 122411941923511385525521),
   (216006, true, 12867786, 5, 41897511216),
   (216015, false, 3600, 1, 12959100),
   (216031, true, 203281923743809, 29419, 1137561055765311571980),
   (216039, false, 13957343, 24, 461962664911),
   (216077, false, 343453613, 287, 329780902609080),
   (216086, true, 67478346, 17, 209987921520),
   (216111, false, 7501945479, 319, 1790527749004260),
   (216114, false, 98283, 7, 3319704891),
   (216145, true, 15233730625, 262, 426277092413625),
   (216161, true, 102244153, 21, 373804623368),
   (216165, true, 893040, 1, 818833500),
   (216169, true, 386324513, 16, 7514954292657),
   (216199, true, 331643533225, 434, 189543273256256205)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 14 := rfl

end CongruentPoints1086

#print axioms CongruentPoints1086.on_curve
#print axioms CongruentPoints1086.indep
#print axioms CongruentPoints1086.count
