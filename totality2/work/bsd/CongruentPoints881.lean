/-
  bsd/CongruentPoints881.lean — T39 goal G873: points for congruent curves in 175001–175200 with Tunnell A = 2B
  (n = 175026, 175030, 175057, 175070, 175130, 175182), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints881
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (175026, true, 82349733, 17, 589706438013),
   (175030, true, 598230, 1, 442455600),
   (175057, false, 19375, 1, 24217200),
   (175070, true, 1955850625, 38, 85771913774625),
   (175130, true, 1687805, 1, 2180885175),
   (175182, true, 18546197173, 181, 2401730090552555)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 6 := rfl

end CongruentPoints881

#print axioms CongruentPoints881.on_curve
#print axioms CongruentPoints881.indep
#print axioms CongruentPoints881.count
