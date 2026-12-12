/-
  bsd/CongruentPoints22.lean — T39 goal G74: points for congruent curves in 3801–4000 with Tunnell A = 2B
  (n = 3805, 3815, 3821, 3841, 3842, 3846, 3855, 3865, 3881, 3882, 3885, 3886, 3894, 3895, 3899, 3910, 3927, 3930, 3934, 3939, 3949, 3957, 3965, 3981, 3983, 3985, 3990, 3991, 3999), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints22
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (3805, true, 2895605, 11, 4864616400),
   (3815, true, 3433609, 30, 50696227),
   (3821, true, 515315469714721, 218450, 10941158979024513966519),
   (3841, true, 641447, 11, 354078744),
   (3842, true, 3690241, 30, 2476151711),
   (3846, false, 79202, 9, 84791512),
   (3855, false, 731025, 17, 718815600),
   (3865, false, 2944656, 29, 2361931572),
   (3881, true, 153649104361, 3160, 58280293402449141),
   (3882, true, 4332, 1, 126540),
   (3885, true, 28749, 1, 4829832),
   (3886, true, 260362, 7, 90605976),
   (3894, false, 28322, 3, 3473848),
   (3895, true, 15625, 2, 148125),
   (3899, true, 12682012, 57, 2133677854),
   (3910, true, 449650, 9, 214033400),
   (3927, true, 87785313, 34, 821393610345),
   (3930, true, 515205, 11, 142307325),
   (3934, true, 1105454, 13, 928581360),
   (3939, true, 132613, 1, 48271132),
   (3949, true, 30899, 1, 5386920),
   (3957, true, 24843, 1, 3865680),
   (3965, true, 184525, 3, 77768900),
   (3981, false, 192027, 7, 15037308),
   (3983, false, 370881, 25, 1499109528),
   (3985, false, 451584, 73, 14267408736),
   (3990, true, 7350, 1, 529200),
   (3991, true, 100393288801, 5015, 614601724959924),
   (3999, true, 8511856, 15, 24694274996)]

theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
theorem count : pts.length = 29 := rfl

end CongruentPoints22

#print axioms CongruentPoints22.on_curve
#print axioms CongruentPoints22.indep
#print axioms CongruentPoints22.count
