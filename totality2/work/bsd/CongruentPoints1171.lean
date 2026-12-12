/-
  bsd/CongruentPoints1171.lean — T39 goal G902: points for congruent curves in 233001–233200 with Tunnell A = 2B
  (n = 233006, 233030, 233049, 233059, 233079, 233103, 233115, 233137, 233174, 233182), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1171
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (233006, true, 421362, 1, 227891664),
   (233030, false, 76230, 1, 60799200),
   (233049, true, 25957257, 7, 118762631856),
   (233059, false, 103684, 1, 67209450),
   (233079, false, 19545687, 11, 89884473588),
   (233103, true, 1221025, 2, 871136695),
   (233115, false, 108900, 1, 68017950),
   (233137, true, 3041815132938409, 28770, 167426247378480471984077),
   (233174, false, 7897428, 103, 6951766826004),
   (233182, true, 3308382, 1, 6002636640)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints1171

#print axioms CongruentPoints1171.on_curve
#print axioms CongruentPoints1171.indep
#print axioms CongruentPoints1171.count
