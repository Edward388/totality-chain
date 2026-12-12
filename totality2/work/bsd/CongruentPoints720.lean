/-
  bsd/CongruentPoints720.lean — T39 goal G843: points for congruent curves in 142801–143000 with Tunnell A = 2B
  (n = 142834, 142859, 142865, 142870, 142890, 142919, 142926, 142935, 142941, 142959, 142985, 142989, 142998), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints720
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (142834, false, 9070135442, 689, 6399651028520112),
   (142859, true, 621672013, 7, 15499384091388),
   (142865, true, 2675014293420750649, 3949279, 2420752886210624885447561868),
   (142870, true, 19460574, 11, 39423392568),
   (142890, true, 3725964, 1, 7186846788),
   (142919, true, 208426969, 1, 3009059444040),
   (142926, true, 146412, 1, 12152196),
   (142935, true, 1651225, 3, 1330257700),
   (142941, true, 2362369, 4, 909512065),
   (142959, true, 1893059723097134761, 3362898, 1354979578488886312121759795),
   (142985, true, 1886147697635355625, 3334204, 1394412311355862184374900875),
   (142989, false, 3363899, 5, 2218299776),
   (142998, false, 96123, 1, 32824125)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 13 := rfl

end CongruentPoints720

#print axioms CongruentPoints720.on_curve
#print axioms CongruentPoints720.indep
#print axioms CongruentPoints720.count
