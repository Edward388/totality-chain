/-
  bsd/CongruentPoints1014.lean — T39 goal G886: points for congruent curves in 201601–201800 with Tunnell A = 2B
  (n = 201613, 201614, 201630, 201665, 201729, 201749, 201773, 201795), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1014
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (201613, false, 42282157, 19, 385212204420),
   (201614, true, 236992, 1, 60641616),
   (201630, true, 284350, 1, 106915600),
   (201665, true, 4535349025, 117, 242334613009900),
   (201729, true, 3068040246551449, 55685, 166368863781287225266832),
   (201749, true, 22590993312030025, 176638, 3261017189002597171472835),
   (201773, false, 9477, 1, 19620900),
   (201795, false, 3089295, 4, 1649644425)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 8 := rfl

end CongruentPoints1014

#print axioms CongruentPoints1014.on_curve
#print axioms CongruentPoints1014.indep
#print axioms CongruentPoints1014.count
