/-
  bsd/CongruentPoints897.lean — T39 goal G875: points for congruent curves in 178201–178400 with Tunnell A = 2B
  (n = 178205, 178239, 178241, 178269, 178345, 178365, 178391, 178394), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints897
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (178205, false, 508805, 9, 10289887300),
   (178239, true, 84699777, 14, 710119247769),
   (178241, true, 19002346801, 281, 1759988111040720),
   (178269, true, 38803219, 5, 240114319172),
   (178345, true, 168374941027969, 14247, 2133730407247507114228),
   (178365, true, 16580685, 7, 57374400600),
   (178391, true, 435515161, 39, 7109318685520),
   (178394, false, 4632824375, 354, 1488599984498075)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 8 := rfl

end CongruentPoints897

#print axioms CongruentPoints897.on_curve
#print axioms CongruentPoints897.indep
#print axioms CongruentPoints897.count
