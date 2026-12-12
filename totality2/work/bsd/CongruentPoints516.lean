/-
  bsd/CongruentPoints516.lean — T39 goal G772: points for congruent curves in 102001–102200 with Tunnell A = 2B
  (n = 102030, 102074, 102102, 102109, 102134, 102143), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints516
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (102030, true, 3652674, 5, 4996858032),
   (102074, false, 1228927, 8, 7112698047),
   (102102, true, 200277, 1, 77106645),
   (102109, true, 1021468, 3, 450710722),
   (102134, true, 558009109, 51, 11591842083605),
   (102143, true, 152778247247, 73, 59715837628794360)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 6 := rfl

end CongruentPoints516

#print axioms CongruentPoints516.on_curve
#print axioms CongruentPoints516.indep
#print axioms CongruentPoints516.count
