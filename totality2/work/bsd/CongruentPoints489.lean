/-
  bsd/CongruentPoints489.lean — T39 goal G735: points for congruent curves in 96601–96800 with Tunnell A = 2B
  (n = 96602, 96607, 96621, 96627, 96629, 96635, 96657, 96670, 96685, 96689, 96690, 96707, 96719, 96730, 96751, 96761), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints489
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (96602, true, 1057100, 1, 1082313540),
   (96607, true, 275462274025, 1614, 58787985928937005),
   (96621, true, 492307, 1, 338707216),
   (96627, true, 3727138204, 195, 38199500456642),
   (96629, true, 655702316689225, 13202, 16784823284265049977405),
   (96635, false, 26411, 3, 141276212),
   (96657, true, 33989337393, 274, 6121862832641985),
   (96670, true, 206045, 1, 82595625),
   (96685, true, 1836667326169, 2358, 2380110194007282347),
   (96689, false, 2511, 1, 4843440),
   (96690, false, 93750, 1, 7245000),
   (96707, false, 1249924, 85, 781154377926),
   (96719, true, 97969, 1, 4882800),
   (96730, true, 4970970, 7, 3340724400),
   (96751, true, 11538800528161, 6167, 37149563190344281440),
   (96761, true, 174087, 1, 60382176)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 16 := rfl

end CongruentPoints489

#print axioms CongruentPoints489.on_curve
#print axioms CongruentPoints489.indep
#print axioms CongruentPoints489.count
