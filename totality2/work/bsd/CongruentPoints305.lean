/-
  bsd/CongruentPoints305.lean — T39 goal G379: points for congruent curves in 59801–60000 with Tunnell A = 2B
  (n = 59837, 59845, 59847, 59849, 59865, 59885, 59902, 59942, 59977, 59997), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints305
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (59837, true, 80613, 1, 15337140),
   (59845, true, 363967807143528025, 850398, 218022994993941654238891925),
   (59847, true, 2537260308000625, 82953, 126110222461574632045900),
   (59849, true, 36926833, 16, 204168459657),
   (59865, true, 33658599, 19, 149705477532),
   (59885, true, 243049, 2, 20287443),
   (59902, true, 264706938, 41, 3982957060440),
   (59942, true, 772108, 1, 676401180),
   (59977, true, 8728230625, 294, 656016292246825),
   (59997, false, 204687, 2, 56683935)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints305

#print axioms CongruentPoints305.on_curve
#print axioms CongruentPoints305.indep
#print axioms CongruentPoints305.count
