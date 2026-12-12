/-
  bsd/CongruentPoints872.lean — T39 goal G872: points for congruent curves in 173201–173400 with Tunnell A = 2B
  (n = 173201, 173218, 173226, 173271, 173279, 173285, 173289, 173310, 173318, 173333, 173346, 173355, 173366, 173382, 173383), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints872
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (173201, true, 292854769, 30, 4242680304353),
   (173218, false, 49980002, 17, 19999999200),
   (173226, true, 179574, 1, 20054160),
   (173271, true, 174832, 1, 9746884),
   (173279, true, 642672049, 41, 14522861321760),
   (173285, false, 102463235, 71, 8781187869300),
   (173289, true, 5242350366221929, 97669, 360203421633875150746940),
   (173310, true, 2696640, 1, 4419118800),
   (173318, true, 1737464060641, 2910, 1225728103529919311),
   (173333, true, 2922475, 3, 4224729860),
   (173346, true, 263133, 1, 101549097),
   (173355, true, 62903100, 7, 494324011350),
   (173366, true, 132362809489, 586, 43010051997232665),
   (173382, true, 204693, 1, 49225365),
   (173383, true, 1982475625, 23, 88175207351400)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 15 := rfl

end CongruentPoints872

#print axioms CongruentPoints872.on_curve
#print axioms CongruentPoints872.indep
#print axioms CongruentPoints872.count
