/-
  bsd/CongruentPoints845.lean — T39 goal G869: points for congruent curves in 167801–168000 with Tunnell A = 2B
  (n = 167851, 167854, 167869, 167889, 167910, 167926, 167943, 167979), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints845
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (167851, true, 13623597, 7, 40087340124),
   (167854, true, 2012018, 1, 2844010512),
   (167869, false, 3261636, 5, 4769423862),
   (167889, true, 386775, 1, 216697140),
   (167910, true, 223494, 1, 69730128),
   (167926, false, 761378, 3, 1139174504),
   (167943, true, 14067696, 5, 50358834756),
   (167979, true, 189525, 1, 38208240)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 8 := rfl

end CongruentPoints845

#print axioms CongruentPoints845.on_curve
#print axioms CongruentPoints845.indep
#print axioms CongruentPoints845.count
