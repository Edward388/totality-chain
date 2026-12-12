/-
  bsd/CongruentPoints707.lean — T39 goal G842: points for congruent curves in 140201–140400 with Tunnell A = 2B
  (n = 140230, 140233, 140254, 140262, 140286, 140315, 140327, 140374, 140378), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints707
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (140230, true, 53147170, 19, 117986717400),
   (140233, false, 13225, 1, 16054920),
   (140254, true, 7954233105625, 678, 22432785551871897475),
   (140262, false, 126150, 1, 21777840),
   (140286, true, 927522, 1, 883000944),
   (140315, true, 269059, 1, 119082348),
   (140327, true, 155341050760921, 32965, 369098100162530234844),
   (140374, true, 297674, 1, 143217360),
   (140378, true, 153328, 1, 24149160)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 9 := rfl

end CongruentPoints707

#print axioms CongruentPoints707.on_curve
#print axioms CongruentPoints707.indep
#print axioms CongruentPoints707.count
