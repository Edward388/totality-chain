/-
  bsd/CongruentPoints916.lean — T39 goal G877: points for congruent curves in 182001–182200 with Tunnell A = 2B
  (n = 182001, 182005, 182006, 182033, 182039, 182046, 182085, 182095, 182113, 182149, 182161, 182166, 182185, 182191), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints916
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (182001, true, 10545895983, 221, 582729743854692),
   (182005, true, 356445, 1, 182975100),
   (182006, true, 8375158, 1, 24231870432),
   (182033, true, 2911763419321, 3710, 2531405886619430619),
   (182039, true, 206492, 1, 44292534),
   (182046, false, 54150, 1, 40444920),
   (182085, true, 1758364, 1, 2319113762),
   (182095, true, 388380235243225, 1958, 7653938689881655802475),
   (182113, true, 40495470891568225, 470436, 792681731881773175525265),
   (182149, true, 117922816, 25, 333916103136),
   (182161, true, 1687567, 3, 519770636),
   (182166, true, 9502993, 6, 21201177383),
   (182185, true, 493966615, 49, 5100289061400),
   (182191, false, 128466063, 28, 707743575561)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 14 := rfl

end CongruentPoints916

#print axioms CongruentPoints916.on_curve
#print axioms CongruentPoints916.indep
#print axioms CongruentPoints916.count
