/-
  bsd/CongruentPoints213.lean — T39 goal G280: points for congruent curves in 41401–41600 with Tunnell A = 2B
  (n = 41403, 41439, 41446, 41447, 41469, 41470, 41471, 41474, 41477, 41485, 41495, 41511, 41582), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints213
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (41403, true, 33016780947, 599, 5357758382329500),
   (41439, true, 47937, 1, 5276376),
   (41446, true, 8102693, 13, 11594953683),
   (41447, true, 4085872, 1, 8258568780),
   (41469, true, 171469699921, 600, 70734095523944281),
   (41470, true, 87725, 1, 22896225),
   (41471, true, 2080848896, 143, 86680129586400),
   (41474, false, 576, 1, 995280),
   (41477, true, 46495717, 27, 240847814060),
   (41485, true, 17555974300225, 15642, 60018543809463255175),
   (41495, true, 931225, 3, 823202900),
   (41511, true, 3587171449, 53, 214732922291540),
   (41582, true, 41650, 1, 485520)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 13 := rfl

end CongruentPoints213

#print axioms CongruentPoints213.on_curve
#print axioms CongruentPoints213.indep
#print axioms CongruentPoints213.count
