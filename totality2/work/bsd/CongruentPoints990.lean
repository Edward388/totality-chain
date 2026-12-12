/-
  bsd/CongruentPoints990.lean — T39 goal G884: points for congruent curves in 196801–197000 with Tunnell A = 2B
  (n = 196847, 196854, 196878, 196903, 196930, 196981, 196987), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints990
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (196847, false, 670761, 5, 3992828112),
   (196854, true, 2384221, 1, 3668887495),
   (196878, false, 1263603, 7, 10750798575),
   (196903, true, 31866025, 7, 171440320920),
   (196930, false, 70658766, 19, 65852339952),
   (196981, false, 44100, 1, 40316010),
   (196987, true, 36787388, 1, 223121901750)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 7 := rfl

end CongruentPoints990

#print axioms CongruentPoints990.on_curve
#print axioms CongruentPoints990.indep
#print axioms CongruentPoints990.count
