/-
  bsd/CongruentPoints761.lean — T39 goal G847: points for congruent curves in 151001–151200 with Tunnell A = 2B
  (n = 151045, 151081, 151130, 151145, 151170, 151183), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints761
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (151045, true, 29910500509575625, 334686, 4265776346901680867055875),
   (151081, false, 476847, 4, 1636442073),
   (151130, true, 15035650, 3, 58062932200),
   (151145, true, 168551280, 23, 1926377261100),
   (151170, true, 453750, 1, 288189000),
   (151183, true, 222796657, 36, 1583078649335)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 6 := rfl

end CongruentPoints761

#print axioms CongruentPoints761.on_curve
#print axioms CongruentPoints761.indep
#print axioms CongruentPoints761.count
