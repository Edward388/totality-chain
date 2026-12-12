/-
  bsd/CongruentPoints1040.lean — T39 goal G889: points for congruent curves in 206801–207000 with Tunnell A = 2B
  (n = 206810, 206845, 206851, 206861, 206862, 206867, 206894, 206895, 206921, 206934, 206945, 206961, 206962), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1040
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (206810, true, 86225505921361, 5842, 797983110762204489159),
   (206845, true, 1928845, 3, 701145100),
   (206851, true, 1758395821, 73, 57448078582440),
   (206861, true, 22069522148041, 5100, 100550327985146787589),
   (206862, false, 88086527, 48, 4396134573055),
   (206867, true, 1062598597, 71, 6652565173380),
   (206894, true, 4653056, 1, 10027153920),
   (206895, true, 260447936281, 989, 83671306913898496),
   (206921, true, 79299025, 17, 463768018740),
   (206934, true, 3944607744, 29, 247504244803200),
   (206945, true, 39930030625, 398, 4555917563952375),
   (206961, false, 23441127, 14, 160284182283),
   (206962, true, 207088, 1, 3286920)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 13 := rfl

end CongruentPoints1040

#print axioms CongruentPoints1040.on_curve
#print axioms CongruentPoints1040.indep
#print axioms CongruentPoints1040.count
