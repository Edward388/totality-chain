/-
  bsd/CongruentPoints1029.lean — T39 goal G888: points for congruent curves in 204601–204800 with Tunnell A = 2B
  (n = 204601, 204610, 204614, 204630, 204631, 204638, 204646, 204711, 204713, 204717, 204726, 204753, 204755, 204765, 204789, 204793), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1029
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (204601, true, 2873429390378911225, 1184688, 4846422435646607120188295155),
   (204610, true, 670810, 1, 523231800),
   (204614, false, 503772116, 137, 85452442566540),
   (204630, false, 135186330, 59, 8131566009600),
   (204631, true, 61669609, 17, 137325411000),
   (204638, true, 5642350, 3, 12668526640),
   (204646, true, 3690241, 2, 6912343905),
   (204711, false, 9196768737, 227, 495454130947152),
   (204713, false, 3936256, 5, 6489233472),
   (204717, false, 1829883, 7, 13341744900),
   (204726, true, 1460349, 1, 1747329705),
   (204753, false, 21152832, 13, 125950070520),
   (204755, false, 6975, 2, 68399175),
   (204765, true, 114873165, 13, 1174003746300),
   (204789, true, 543036, 1, 370622070),
   (204793, true, 30044481359512776025, 11767392, 54398781277590451718735802845)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 16 := rfl

end CongruentPoints1029

#print axioms CongruentPoints1029.on_curve
#print axioms CongruentPoints1029.indep
#print axioms CongruentPoints1029.count
