/-
  bsd/CongruentPoints705.lean — T39 goal G841: points for congruent curves in 139801–140000 with Tunnell A = 2B
  (n = 139839, 139845, 139854, 139873, 139893, 139909, 139921, 139933, 139934, 139938, 139945, 139961, 139971, 139978, 139985), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints705
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (139839, false, 51013347108, 1519, 71959617341935254),
   (139845, false, 605, 1, 3439700),
   (139854, true, 1753554, 1, 2314691280),
   (139873, true, 172329287130625, 10854, 2251873733430233582425),
   (139893, true, 714025, 2, 374775245),
   (139909, true, 139932, 1, 949026),
   (139921, false, 529, 1, 3218160),
   (139933, false, 873956, 5, 3166731678),
   (139934, false, 138384, 1, 7726440),
   (139938, false, 1590297762, 257, 363091089493440),
   (139945, false, 38025, 1, 26262600),
   (139961, false, 4761, 1, 9651720),
   (139971, false, 1296, 1, 5038740),
   (139978, true, 18773878, 7, 75721854480),
   (139985, true, 1063836398415025, 42848, 33670850754167388314775)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 15 := rfl

end CongruentPoints705

#print axioms CongruentPoints705.on_curve
#print axioms CongruentPoints705.indep
#print axioms CongruentPoints705.count
