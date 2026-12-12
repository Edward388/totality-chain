/-
  bsd/CongruentPoints565.lean — T39 goal G782: points for congruent curves in 111801–112000 with Tunnell A = 2B
  (n = 111859, 111874, 111886, 111895, 111917, 111941, 111954), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints565
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (111859, false, 2795584, 5, 118021464),
   (111874, true, 109041709, 3, 1138598111105),
   (111886, false, 111843, 1, 1037289),
   (111895, false, 5274521, 9, 16927657208),
   (111917, true, 1789333, 1, 2388831900),
   (111941, true, 30629116, 15, 96458574086),
   (111954, true, 478927509, 11, 10476853693605)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 7 := rfl

end CongruentPoints565

#print axioms CongruentPoints565.on_curve
#print axioms CongruentPoints565.indep
#print axioms CongruentPoints565.count
