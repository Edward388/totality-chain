/-
  bsd/CongruentPoints1126.lean — T39 goal G898: points for congruent curves in 224001–224200 with Tunnell A = 2B
  (n = 224005, 224031, 224049, 224053, 224070, 224105, 224135, 224146, 224170, 224191), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1126
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (224005, true, 1817600, 1, 2431778400),
   (224031, true, 1985281, 1, 2779393400),
   (224049, true, 236992, 1, 37605736),
   (224053, true, 3294874801, 30, 188774585525951),
   (224070, true, 258800850, 31, 2309538785400),
   (224105, true, 931095, 1, 872031600),
   (224135, true, 130007119225, 497, 42413157150547800),
   (224146, true, 1763577, 2, 2016782061),
   (224170, true, 86641705, 18, 439706652875),
   (224191, true, 2078657545736209, 63070, 85605814726651561235823)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints1126

#print axioms CongruentPoints1126.on_curve
#print axioms CongruentPoints1126.indep
#print axioms CongruentPoints1126.count
