/-
  bsd/CongruentPoints807.lean — T39 goal G857: points for congruent curves in 160201–160400 with Tunnell A = 2B
  (n = 160235, 160251, 160270, 160303, 160313, 160318, 160341, 160345, 160354, 160370, 160383, 160390), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints807
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (160235, true, 96738516315, 101, 30084107351216100),
   (160251, true, 1217307, 1, 1331386056),
   (160270, true, 894645, 1, 832516875),
   (160303, true, 3439228, 1, 6371169870),
   (160313, true, 77561927955625, 3529, 682855742116179067800),
   (160318, true, 590380814398, 1631, 313687102720640160),
   (160341, true, 6991275, 1, 18480781440),
   (160345, true, 3826753651681, 4118, 5267413418205672279),
   (160354, false, 123904, 1, 35830080),
   (160370, true, 206045, 1, 58722825),
   (160383, false, 31189572, 97, 8425850074110),
   (160390, true, 3478225, 2, 6375586425)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 12 := rfl

end CongruentPoints807

#print axioms CongruentPoints807.on_curve
#print axioms CongruentPoints807.indep
#print axioms CongruentPoints807.count
