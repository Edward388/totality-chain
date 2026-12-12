/-
  bsd/CongruentPoints1058.lean — T39 goal G891: points for congruent curves in 210401–210600 with Tunnell A = 2B
  (n = 210410, 210457, 210490, 210511, 210535, 210541, 210545, 210565, 210567, 210593), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1058
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (210410, false, 193600, 1, 36260400),
   (210457, false, 152100, 1, 56728230),
   (210490, false, 8350191, 8, 30547492473),
   (210511, true, 1075369, 2, 693613005),
   (210535, true, 1974025, 3, 777779900),
   (210541, true, 641102608525, 1023, 482054608003846040),
   (210545, true, 187290857430625, 10492, 2543453131147136427375),
   (210565, true, 212635, 1, 13648200),
   (210567, false, 70862511, 25, 933532254612),
   (210593, true, 5324001633, 38, 387835604870505)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints1058

#print axioms CongruentPoints1058.on_curve
#print axioms CongruentPoints1058.indep
#print axioms CongruentPoints1058.count
