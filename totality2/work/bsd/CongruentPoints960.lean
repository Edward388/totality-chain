/-
  bsd/CongruentPoints960.lean — T39 goal G881: points for congruent curves in 190801–191000 with Tunnell A = 2B
  (n = 190805, 190830, 190834, 190841, 190842, 190883, 190903, 190906, 190913, 190959, 190978, 190986, 190991, 190995), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints960
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (190805, true, 198400, 1, 24217200),
   (190830, true, 306030, 1, 132350400),
   (190834, false, 6845643, 47, 1102811589579),
   (190841, true, 712327, 1, 579222336),
   (190842, false, 65771339711, 2540, 315311058893706337),
   (190883, false, 2428447, 4, 2886244305),
   (190903, true, 26943980555411089, 333030, 2735329166511695633984687),
   (190906, false, 404496, 5, 3024484008),
   (190913, true, 61268707369489, 16905, 218212428471141586112),
   (190959, true, 21154860352881025, 231363, 2693885545028062046666060),
   (190978, true, 347778, 1, 171403680),
   (190986, true, 231852, 1, 63295596),
   (190991, true, 257171708641, 957, 95603621101707500),
   (190995, true, 69483981, 5, 577828785996)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 14 := rfl

end CongruentPoints960

#print axioms CongruentPoints960.on_curve
#print axioms CongruentPoints960.indep
#print axioms CongruentPoints960.count
