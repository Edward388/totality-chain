/-
  bsd/CongruentPoints285.lean — T39 goal G358: points for congruent curves in 55801–56000 with Tunnell A = 2B
  (n = 55801, 55830, 55842, 55859, 55874, 55910, 55911, 55913, 55918, 55946, 55959, 55965, 55970, 55974, 55986, 55991, 55993), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints285
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (55801, false, 469409, 3, 122309560),
   (55830, false, 27208426686, 817, 4200392151221112),
   (55842, false, 65600, 3, 127621520),
   (55859, true, 803119155173449, 119892, 503786614059967208005),
   (55874, true, 62426, 1, 6956040),
   (55910, true, 59290, 1, 4804800),
   (55911, true, 2787694379501641, 90434, 145192901798986996244995),
   (55913, true, 1590121, 5, 955843044),
   (55918, true, 1289618, 1, 1463130240),
   (55946, true, 11943404, 7, 40173507660),
   (55959, false, 42527, 32, 11816861777),
   (55965, true, 152971, 1, 55681444),
   (55970, false, 334080, 11, 3909640800),
   (55974, false, 6745152, 11, 1589306832),
   (55986, true, 74629338, 19, 620617574808),
   (55991, true, 133225, 1, 44124120),
   (55993, true, 613312, 3, 273763000)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 17 := rfl

end CongruentPoints285

#print axioms CongruentPoints285.on_curve
#print axioms CongruentPoints285.indep
#print axioms CongruentPoints285.count
