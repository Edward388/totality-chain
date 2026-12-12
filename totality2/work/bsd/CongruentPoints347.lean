/-
  bsd/CongruentPoints347.lean — T39 goal G468: points for congruent curves in 68201–68400 with Tunnell A = 2B
  (n = 68230, 68237, 68255, 68262, 68289, 68295, 68309, 68322, 68329, 68334, 68335, 68353, 68379, 68394), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints347
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (68230, false, 292820, 7, 1802186100),
   (68237, true, 610956833086681, 81220, 10210583401366603004829),
   (68255, true, 455455, 1, 303903600),
   (68262, false, 54150, 1, 9671760),
   (68289, true, 69628, 1, 3585842),
   (68295, true, 616225, 3, 34508600),
   (68309, true, 813483, 1, 731115792),
   (68322, true, 150479977, 46, 512275253525),
   (68329, true, 679100094083401, 61663, 16350704030580860283720),
   (68334, false, 611618, 3, 50415904),
   (68335, true, 45724588540, 739, 5649472190593950),
   (68353, true, 1717000111578433081, 2105655, 2214535805967030727162949396),
   (68379, true, 2946243, 1, 5055752988),
   (68394, true, 187958454, 47, 1532955165840)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 14 := rfl

end CongruentPoints347

#print axioms CongruentPoints347.on_curve
#print axioms CongruentPoints347.indep
#print axioms CongruentPoints347.count
