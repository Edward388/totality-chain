/-
  bsd/CongruentPoints818.lean — T39 goal G858: points for congruent curves in 162401–162600 with Tunnell A = 2B
  (n = 162401, 162433, 162434, 162454, 162466, 162494, 162519, 162559, 162565, 162591), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints818
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (162401, false, 159201, 1, 12799920),
   (162433, false, 39685087, 17, 157962264720),
   (162434, true, 167042, 1, 15925056),
   (162454, false, 1128002, 3, 987961528),
   (162466, true, 84260080890241, 20618, 443071766492566083105),
   (162494, true, 28481650, 3, 151800936560),
   (162519, true, 896443420642225, 20522, 26761763788798258096255),
   (162559, true, 52446954169, 471, 8721147745506140),
   (162565, true, 17329429, 3, 71882471492),
   (162591, true, 302016, 1, 139871160)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints818

#print axioms CongruentPoints818.on_curve
#print axioms CongruentPoints818.indep
#print axioms CongruentPoints818.count
