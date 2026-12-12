/-
  bsd/CongruentPoints572.lean — T39 goal G784: points for congruent curves in 113201–113400 with Tunnell A = 2B
  (n = 113245, 113261, 113262, 113270, 113295, 113331, 113334, 113335, 113365, 113367, 113370, 113389), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints572
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (113245, true, 113600, 1, 3024600),
   (113261, false, 164836, 5, 1147649538),
   (113262, true, 299538, 1, 151765920),
   (113270, true, 358116601, 30, 6496605009901),
   (113295, true, 723345, 1, 607609800),
   (113331, false, 97344, 1, 18106920),
   (113334, false, 1587, 1, 4514463),
   (113335, true, 1423249, 3, 1184143168),
   (113365, false, 224516, 9, 4349684998),
   (113367, true, 1375605873, 34, 50788007611425),
   (113370, false, 247623870, 179, 57028115125800),
   (113389, false, 2196324, 5, 2655976674)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 12 := rfl

end CongruentPoints572

#print axioms CongruentPoints572.on_curve
#print axioms CongruentPoints572.indep
#print axioms CongruentPoints572.count
