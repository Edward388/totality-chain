/-
  bsd/CongruentPoints424.lean — T39 goal G642: points for congruent curves in 83601–83800 with Tunnell A = 2B
  (n = 83614, 83629, 83670, 83681, 83694, 83715, 83753, 83762, 83766, 83793), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints424
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (83614, true, 12501457, 12, 11893342951),
   (83629, false, 3603691, 127, 2560569500580),
   (83670, true, 24223854735621025, 81508, 3769211499453616870716175),
   (83681, false, 82369, 1, 4236120),
   (83694, true, 560106, 1, 414478440),
   (83715, true, 126960, 1, 34010100),
   (83753, true, 672105625, 67, 14443148199300),
   (83762, true, 114688, 1, 26530560),
   (83766, false, 5059103, 52, 509334234031),
   (83793, false, 69632, 1, 12299840)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints424

#print axioms CongruentPoints424.on_curve
#print axioms CongruentPoints424.indep
#print axioms CongruentPoints424.count
