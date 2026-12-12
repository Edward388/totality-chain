/-
  bsd/CongruentPoints865.lean — T39 goal G871: points for congruent curves in 171801–172000 with Tunnell A = 2B
  (n = 171815, 171821, 171831, 171834, 171838, 171842, 171901, 171921, 171930, 171969, 171971, 171995), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints865
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (171815, true, 1176984142321, 846, 1269908739261955169),
   (171821, false, 132496, 1, 39819780),
   (171831, true, 12717932220841, 7631, 27995165062949655440),
   (171834, false, 468, 1, 3717324),
   (171838, true, 709508299740409, 41480, 17179790013655360168077),
   (171842, true, 101129017, 18, 848978097715),
   (171901, true, 74433133, 19, 354599445612),
   (171921, false, 76313, 3, 426915424),
   (171930, false, 4068020, 7, 14879527300),
   (171969, true, 1705953, 1, 2216831688),
   (171971, true, 3728020077351875881, 1515906, 7157535469961748393484292275),
   (171995, true, 3553225, 2, 6571081725)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 12 := rfl

end CongruentPoints865

#print axioms CongruentPoints865.on_curve
#print axioms CongruentPoints865.indep
#print axioms CongruentPoints865.count
