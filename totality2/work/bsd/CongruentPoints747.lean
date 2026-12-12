/-
  bsd/CongruentPoints747.lean — T39 goal G846: points for congruent curves in 148201–148400 with Tunnell A = 2B
  (n = 148206, 148214, 148215, 148234, 148241, 148242, 148247, 148278, 148285, 148310, 148335, 148349, 148390), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints747
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (148206, false, 62475, 1, 33591915),
   (148214, true, 802582, 1, 706641936),
   (148215, true, 1311025, 1, 1491499900),
   (148234, true, 146191193, 14, 1732332096573),
   (148241, true, 10268278190895169, 197795, 858652010276196450991572),
   (148242, true, 59074437, 19, 192287292435),
   (148247, true, 4767685827012665881, 772835, 10408461378983206923452446596),
   (148278, true, 281876478, 43, 1099318264200),
   (148285, true, 21009235, 7, 90355168800),
   (148310, true, 204490, 1, 63663600),
   (148335, true, 4218775, 1, 8659861100),
   (148349, false, 465124, 5, 2509380126),
   (148390, false, 31454291, 15, 62796548177)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 13 := rfl

end CongruentPoints747

#print axioms CongruentPoints747.on_curve
#print axioms CongruentPoints747.indep
#print axioms CongruentPoints747.count
