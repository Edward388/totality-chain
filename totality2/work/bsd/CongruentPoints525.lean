/-
  bsd/CongruentPoints525.lean — T39 goal G772: points for congruent curves in 103801–104000 with Tunnell A = 2B
  (n = 103810, 103845, 103846, 103847, 103849, 103859, 103865, 103870, 103877, 103879, 103881, 103883, 103891, 103915, 103961, 103965, 103966, 103969, 103974, 103989, 103990), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints525
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (103810, true, 8408890, 9, 198989000),
   (103845, false, 5101124, 17, 66795980426),
   (103846, true, 517123506769, 1694, 303915726716176455),
   (103847, true, 5126697, 7, 1414294440),
   (103849, true, 232826125166881, 47337, 115068630226027084460),
   (103859, false, 23716, 1, 15571710),
   (103865, true, 1078794025, 3, 35432976448900),
   (103870, true, 25672050625, 276, 3913060900126625),
   (103877, true, 36038125, 1, 216342317100),
   (103879, true, 578233, 1, 432544272),
   (103881, true, 11011696, 5, 35510299244),
   (103883, true, 26427379225, 504, 234611057237635),
   (103891, false, 103684, 1, 2110710),
   (103915, true, 618282315, 31, 15171909543000),
   (103961, false, 3174743, 6, 3531358259),
   (103965, false, 124241999, 68, 5176406067049),
   (103966, true, 11800141, 1, 40533484335),
   (103969, true, 690601249240463089, 479159, 573563426918888166983411040),
   (103974, true, 4509973, 1, 9575147413),
   (103989, true, 228939, 1, 97589520),
   (103990, true, 436810, 1, 280394400)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 21 := rfl

end CongruentPoints525

#print axioms CongruentPoints525.on_curve
#print axioms CongruentPoints525.indep
#print axioms CongruentPoints525.count
