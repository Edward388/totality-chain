/-
  bsd/CongruentPoints873.lean — T39 goal G872: points for congruent curves in 173401–173600 with Tunnell A = 2B
  (n = 173446, 173470, 173479, 173485, 173489, 173495, 173513, 173519, 173530, 173545), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints873
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (173446, true, 908209, 2, 558548535),
   (173470, true, 183920, 1, 26208600),
   (173479, true, 1711742422957681, 76985, 56621723217007017420204),
   (173485, true, 357582994318225, 12354, 6743283825344822817425),
   (173489, true, 995072, 1, 977414256),
   (173495, true, 3061873532041, 3131, 4455124975240753164),
   (173513, true, 36261171975625, 4879, 216933616182431603400),
   (173519, false, 170569, 1, 13158180),
   (173530, false, 104358870, 67, 7885988695200),
   (173545, true, 98747105, 23, 361414404300)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints873

#print axioms CongruentPoints873.on_curve
#print axioms CongruentPoints873.indep
#print axioms CongruentPoints873.count
