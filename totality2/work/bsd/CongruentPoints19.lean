/-
  bsd/CongruentPoints19.lean — T39 goal G71: points for congruent curves in 3201–3400 with Tunnell A = 2B
  (n = 3206, 3230, 3239, 3245, 3255, 3265, 3269, 3270, 3278, 3281, 3289, 3290, 3310, 3318, 3335, 3341, 3355, 3358, 3365, 3374, 3379, 3390, 3399), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints19
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (3206, true, 185150, 1, 79656360),
   (3230, true, 549100, 1, 406883100),
   (3239, true, 5707321, 31, 11428498200),
   (3245, true, 70225, 2, 18288975),
   (3255, true, 37975, 3, 4708900),
   (3265, false, 156816, 17, 368463348),
   (3269, true, 525532, 9, 329084686),
   (3270, true, 23805, 1, 3638025),
   (3278, true, 488422, 7, 322358520),
   (3281, true, 18769, 1, 2531760),
   (3289, true, 4225, 1, 172380),
   (3290, true, 1082410, 3, 1125706400),
   (3310, true, 1095610, 13, 986049000),
   (3318, false, 3153750, 31, 834886800),
   (3335, true, 2362369, 26, 1084862247),
   (3341, false, 1156, 5, 2839578),
   (3355, true, 21025, 2, 2346825),
   (3358, true, 133225, 6, 20436715),
   (3365, true, 29900391015625, 17806, 163394962497598528125),
   (3374, true, 977202, 17, 63536304),
   (3379, true, 77500, 3, 19844650),
   (3390, true, 3572160, 7, 6744135600),
   (3399, true, 112089417, 41, 1185173527824)]

theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
theorem count : pts.length = 23 := rfl

end CongruentPoints19

#print axioms CongruentPoints19.on_curve
#print axioms CongruentPoints19.indep
#print axioms CongruentPoints19.count
