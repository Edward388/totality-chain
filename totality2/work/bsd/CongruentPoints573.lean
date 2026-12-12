/-
  bsd/CongruentPoints573.lean — T39 goal G784: points for congruent curves in 113401–113600 with Tunnell A = 2B
  (n = 113430, 113451, 113495, 113505, 113515, 113521, 113529, 113570, 113594, 113597), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints573
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (113430, false, 4004934, 11, 26271621936),
   (113451, false, 85293, 1, 21847644),
   (113495, true, 206827110805225, 40238, 1365101160020014456275),
   (113505, true, 231945, 1, 97416900),
   (113515, false, 1957770191, 252, 306970896146473),
   (113521, true, 3463321, 1, 6441777060),
   (113529, false, 2223081, 5, 2630857572),
   (113570, true, 2302929, 4, 2146961433),
   (113594, true, 1122833, 2, 1088025177),
   (113597, false, 6875, 1, 9401700)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints573

#print axioms CongruentPoints573.on_curve
#print axioms CongruentPoints573.indep
#print axioms CongruentPoints573.count
