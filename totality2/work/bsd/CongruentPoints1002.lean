/-
  bsd/CongruentPoints1002.lean — T39 goal G885: points for congruent curves in 199201–199400 with Tunnell A = 2B
  (n = 199201, 199226, 199230, 199245, 199301, 199310, 199331, 199339, 199349, 199371, 199374, 199383), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1002
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (199201, true, 5990914801, 130, 383566735425951),
   (199226, false, 124780014, 31, 1622047752360),
   (199230, false, 16820, 3, 232536500),
   (199245, false, 676761311, 184, 174599952993487),
   (199301, false, 4100, 1, 12758790),
   (199310, true, 36709900, 9, 199757581100),
   (199331, true, 2601023847361, 660, 4192512630320632609),
   (199339, true, 237346592287249, 24354, 3170607625585728566225),
   (199349, false, 3406741103, 336, 1298460280186439),
   (199371, true, 978123, 1, 947056032),
   (199374, true, 1285326, 1, 1439565120),
   (199383, true, 499299025, 29, 10508864761880)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 12 := rfl

end CongruentPoints1002

#print axioms CongruentPoints1002.on_curve
#print axioms CongruentPoints1002.indep
#print axioms CongruentPoints1002.count
