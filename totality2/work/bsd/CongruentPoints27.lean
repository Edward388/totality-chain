/-
  bsd/CongruentPoints27.lean — T39 goal G79: points for congruent curves in 4801–5000 with Tunnell A = 2B
  (n = 4810, 4821, 4823, 4830, 4834, 4838, 4841, 4843, 4845, 4855, 4862, 4867, 4870, 4879, 4889, 4895, 4898, 4899, 4902, 4921, 4926, 4935, 4981, 4991), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints27
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (4810, true, 34225, 2, 5236425),
   (4821, true, 5547, 1, 204336),
   (4823, true, 1755625, 2, 2326062675),
   (4830, true, 15870, 1, 1904400),
   (4834, false, 784, 1, 133560),
   (4838, true, 6962, 1, 417720),
   (4841, false, 10515263, 48, 12060784351),
   (4843, true, 6525, 1, 353220),
   (4845, true, 664411, 5, 532495216),
   (4855, true, 972324184225, 10142, 822657102131361975),
   (4862, false, 11535732, 83, 106801162260),
   (4867, true, 616225, 6, 463770935),
   (4870, true, 1185845, 11, 1120623525),
   (4879, true, 7921, 1, 555360),
   (4889, false, 15129, 17, 173779320),
   (4895, true, 42025, 2, 7622925),
   (4898, true, 12400, 1, 1268520),
   (4899, false, 2783, 116, 3477603151),
   (4902, false, 164738, 9, 146634040),
   (4921, true, 855625, 13, 186047100),
   (4926, false, 2166, 5, 5730552),
   (4935, true, 33135, 1, 5964300),
   (4981, true, 85849, 2, 24466965),
   (4991, true, 12241430881, 497, 1347518265312960)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
theorem count : pts.length = 24 := rfl

end CongruentPoints27

#print axioms CongruentPoints27.on_curve
#print axioms CongruentPoints27.indep
#print axioms CongruentPoints27.count
