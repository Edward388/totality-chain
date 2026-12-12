/-
  bsd/CongruentPoints172.lean — T39 goal G235: points for congruent curves in 33201–33400 with Tunnell A = 2B
  (n = 33205, 33213, 33215, 33218, 33229, 33231, 33245, 33254, 33258, 33269, 33270, 33278, 33286, 33299, 33305, 33306, 33307, 33319, 33321, 33351, 33361, 33362, 33366, 33367, 33371), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints172
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (33205, true, 37845, 1, 3532200),
   (33213, false, 11163, 1, 3304980),
   (33215, true, 133225, 2, 3597075),
   (33218, false, 4418, 1, 2188320),
   (33229, false, 1071647, 12, 4827599407),
   (33231, false, 26124753, 29, 50739749964),
   (33245, true, 3490802720161, 6432, 5994545081769222641),
   (33254, false, 9042228, 17, 9789263484),
   (33258, true, 93750, 1, 26838000),
   (33269, true, 3157937, 4, 5531540631),
   (33270, true, 812640211854025, 71572, 22650633100921803265925),
   (33278, false, 15478183, 158, 3267803906115),
   (33286, true, 198025, 2, 65229435),
   (33299, false, 271663, 4, 238882791),
   (33305, false, 8100, 1, 2907450),
   (33306, true, 628849, 2, 487357975),
   (33307, true, 137275, 1, 49341480),
   (33319, true, 20375368156, 549, 2530633361872330),
   (33321, true, 249658332, 13, 3943742873994),
   (33351, false, 11025, 1, 3304980),
   (33361, false, 99937, 7, 515804568),
   (33362, true, 18519698, 23, 24156794640),
   (33366, true, 41334, 1, 4960080),
   (33367, true, 875272225, 73, 25354950782460),
   (33371, true, 65774513, 4, 533423509143)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 25 := rfl

end CongruentPoints172

#print axioms CongruentPoints172.on_curve
#print axioms CongruentPoints172.indep
#print axioms CongruentPoints172.count
