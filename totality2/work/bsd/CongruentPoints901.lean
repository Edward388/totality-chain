/-
  bsd/CongruentPoints901.lean — T39 goal G875: points for congruent curves in 179001–179200 with Tunnell A = 2B
  (n = 179031, 179045, 179047, 179081, 179101, 179115, 179119, 179130, 179142, 179151, 179158, 179177, 179186), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints901
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (179031, true, 9083769, 7, 7105314600),
   (179045, true, 7416765495216025, 26158, 638649484782819060600075),
   (179047, true, 1565389225, 87, 30998820465440),
   (179081, true, 65074807, 1, 524949696096),
   (179101, false, 26020475, 19, 301921481160),
   (179115, true, 109998960, 11, 1131058822500),
   (179119, true, 18738598321, 271, 1826786147099760),
   (179130, true, 532350, 1, 365765400),
   (179142, false, 3415104, 5, 5354251056),
   (179151, true, 22034775, 11, 18556468560),
   (179158, false, 22743, 2, 108019275),
   (179177, true, 709956025, 7, 18915331755720),
   (179186, true, 9117486, 1, 27525091440)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 13 := rfl

end CongruentPoints901

#print axioms CongruentPoints901.on_curve
#print axioms CongruentPoints901.indep
#print axioms CongruentPoints901.count
