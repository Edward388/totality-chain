/-
  bsd/CongruentPoints173.lean — T39 goal G236: points for congruent curves in 33401–33600 with Tunnell A = 2B
  (n = 33415, 33441, 33470, 33495, 33501, 33511, 33521, 33535, 33537, 33546, 33553, 33558, 33586, 33594), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints173
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (33415, true, 58549025, 1, 448001460900),
   (33441, false, 181476, 17, 4116329370),
   (33470, false, 292820, 3, 38248100),
   (33495, true, 859705, 4, 623286125),
   (33501, true, 2479771423441, 3954, 3816872616681000305),
   (33511, true, 1095664, 1, 1146338460),
   (33521, true, 88725115198801, 22720, 819690077091191141799),
   (33535, true, 36749635716783025, 897666, 4774542199077143707300225),
   (33537, true, 332906480775625, 45902, 5935712429920103841725),
   (33546, true, 927522, 1, 892692936),
   (33553, true, 17057305057, 88, 2227487271392175),
   (33558, false, 24863, 8, 338628655),
   (33586, true, 319214, 1, 179351760),
   (33594, true, 89100, 1, 24633180)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 14 := rfl

end CongruentPoints173

#print axioms CongruentPoints173.on_curve
#print axioms CongruentPoints173.indep
#print axioms CongruentPoints173.count
