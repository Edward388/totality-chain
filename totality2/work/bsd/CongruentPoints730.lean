/-
  bsd/CongruentPoints730.lean — T39 goal G844: points for congruent curves in 144801–145000 with Tunnell A = 2B
  (n = 144809, 144826, 144849, 144866, 144879, 144919, 144929, 144935, 144969, 144970), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints730
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (144809, true, 159607, 1, 26813976),
   (144826, true, 1133638, 1, 1197121728),
   (144849, true, 24719560903129, 12945, 23261050120522722508),
   (144866, true, 137159069910305041, 957474, 12694703839771433644977625),
   (144879, false, 11272527, 11, 45075504348),
   (144919, true, 266397402769, 995, 115852868267302728),
   (144929, false, 603729, 5, 2775888444),
   (144935, true, 1050625, 1, 1066594500),
   (144969, true, 21999132, 11, 62271242406),
   (144970, true, 178605, 1, 44088975)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints730

#print axioms CongruentPoints730.on_curve
#print axioms CongruentPoints730.indep
#print axioms CongruentPoints730.count
