/-
  bsd/CongruentPoints778.lean — T39 goal G851: points for congruent curves in 154401–154600 with Tunnell A = 2B
  (n = 154401, 154411, 154473, 154479, 154511, 154513, 154518, 154535, 154581, 154583), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints778
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (154401, false, 1648656, 5, 4481459172),
   (154411, true, 8567613, 1, 25073745732),
   (154473, true, 752433, 2, 372454335),
   (154479, true, 224670121, 18, 3282951710285),
   (154511, true, 45323392030225, 5313, 303712979644178843320),
   (154513, true, 75517788025, 658, 9628055462357445),
   (154518, true, 184093, 1, 42936985),
   (154535, true, 3897110976654025, 5373, 243284183475810831136900),
   (154581, false, 3884228, 7, 12815847766),
   (154583, true, 8586383, 7, 11849208540)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints778

#print axioms CongruentPoints778.on_curve
#print axioms CongruentPoints778.indep
#print axioms CongruentPoints778.count
