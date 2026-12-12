/-
  bsd/CongruentPoints876.lean — T39 goal G873: points for congruent curves in 174001–174200 with Tunnell A = 2B
  (n = 174001, 174005, 174011, 174029, 174030, 174031, 174034, 174135, 174174, 174178), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints876
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (174001, true, 15141056401, 49, 1862382496088400),
   (174005, true, 8750266867225, 4814, 22971610812938668725),
   (174011, true, 12333233681238649, 76878, 1364898064096621555882885),
   (174029, true, 3321377, 4, 3299770929),
   (174030, false, 7224020, 9, 32534353700),
   (174031, true, 159053196016, 331, 62975320286607300),
   (174034, true, 178766, 1, 17275440),
   (174135, true, 211185, 1, 54908100),
   (174174, true, 306124, 1, 139286420),
   (174178, true, 1701150025, 54, 66963717310555)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints876

#print axioms CongruentPoints876.on_curve
#print axioms CongruentPoints876.indep
#print axioms CongruentPoints876.count
