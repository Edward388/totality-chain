/-
  bsd/CongruentPoints115.lean — T39 goal G174: points for congruent curves in 21801–22000 with Tunnell A = 2B
  (n = 21831, 21835, 21846, 21855, 21865, 21867, 21885, 21894, 21895, 21913, 21935, 21941, 21945, 21959, 21981, 21991, 21998), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints115
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (21831, true, 5584233, 7, 12951709632),
   (21835, false, 14170475, 27, 27293957900),
   (21846, false, 4434242, 19, 13733213768),
   (21855, true, 68479, 1, 16982792),
   (21865, true, 1342921734025, 4836, 1439001525572445275),
   (21867, false, 17462853, 53, 246092014980),
   (21885, false, 4335, 2, 5756625),
   (21894, false, 578, 1, 526184),
   (21895, true, 697224025, 178, 1843111644075),
   (21913, false, 186624, 5, 222504624),
   (21935, true, 54695025, 43, 271390557900),
   (21941, true, 1906573, 7, 2174097948),
   (21945, true, 43120, 1, 7707700),
   (21959, false, 784, 1, 614460),
   (21981, false, 24548, 13, 582013054),
   (21991, true, 1350489001, 217, 31857153925080),
   (21998, true, 6941457, 4, 18264885255)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 17 := rfl

end CongruentPoints115

#print axioms CongruentPoints115.on_curve
#print axioms CongruentPoints115.indep
#print axioms CongruentPoints115.count
