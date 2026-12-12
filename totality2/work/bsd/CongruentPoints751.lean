/-
  bsd/CongruentPoints751.lean — T39 goal G846: points for congruent curves in 149001–149200 with Tunnell A = 2B
  (n = 149005, 149006, 149039, 149063, 149070, 149073, 149089, 149090, 149110, 149131, 149142, 149145, 149186, 149189), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints751
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (149005, true, 62366794480225, 7878, 487082503233925925975),
   (149006, false, 135252, 1, 22995492),
   (149039, true, 2363612689, 82, 104071997822865),
   (149063, true, 3907362657025, 4477, 4977546294983895120),
   (149070, true, 183750, 1, 46053000),
   (149073, true, 3399375, 1, 6261532200),
   (149089, false, 11236, 1, 15758490),
   (149090, false, 73984, 1, 35207136),
   (149110, false, 17768890, 11, 13190301600),
   (149131, true, 257372, 1, 106416366),
   (149142, false, 103043856, 35, 1531459375272),
   (149145, true, 72931905, 1, 622838468700),
   (149186, true, 1043210478915361, 68724, 24847426607224872487375),
   (149189, true, 120462443929, 158, 41789756544312075)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 14 := rfl

end CongruentPoints751

#print axioms CongruentPoints751.on_curve
#print axioms CongruentPoints751.indep
#print axioms CongruentPoints751.count
