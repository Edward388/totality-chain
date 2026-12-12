/-
  bsd/CongruentPoints1015.lean — T39 goal G886: points for congruent curves in 201801–202000 with Tunnell A = 2B
  (n = 201801, 201877, 201894, 201905, 201927, 201937, 201946, 201995), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1015
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (201801, true, 113210562801, 724, 13573394030431305),
   (201877, true, 83202948049225, 18598, 412695294747682872765),
   (201894, true, 5337024, 5, 4006770768),
   (201905, true, 2834095, 3, 3661351100),
   (201927, false, 906640625, 79, 26356098092500),
   (201937, true, 2863673812023025, 65856, 145902004081930711999945),
   (201946, true, 1841868954, 49, 76259296439040),
   (201995, true, 206045, 1, 18452700)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 8 := rfl

end CongruentPoints1015

#print axioms CongruentPoints1015.on_curve
#print axioms CongruentPoints1015.indep
#print axioms CongruentPoints1015.count
