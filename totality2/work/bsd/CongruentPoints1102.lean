/-
  bsd/CongruentPoints1102.lean — T39 goal G895: points for congruent curves in 219201–219400 with Tunnell A = 2B
  (n = 219201, 219219, 219239, 219241, 219282, 219323, 219355, 219385, 219390, 219398), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1102
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (219201, false, 2846079, 5, 7900377156),
   (219219, false, 213444, 5, 2530058454),
   (219239, true, 957777352921, 1169, 890299277673121800),
   (219241, false, 5151641, 7, 21396701040),
   (219282, true, 277725, 1, 89816265),
   (219323, true, 997477, 1, 971837880),
   (219355, false, 218405, 1, 9530400),
   (219385, false, 127449, 1, 63748776),
   (219390, true, 417150, 1, 229154400),
   (219398, true, 295309708, 11, 5054225652420)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints1102

#print axioms CongruentPoints1102.on_curve
#print axioms CongruentPoints1102.indep
#print axioms CongruentPoints1102.count
