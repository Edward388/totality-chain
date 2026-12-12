/-
  bsd/CongruentPoints1050.lean — T39 goal G890: points for congruent curves in 208801–209000 with Tunnell A = 2B
  (n = 208830, 208831, 208865, 208886, 208923, 208929, 208978, 208981), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1050
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (208830, true, 7063350, 1, 18764033400),
   (208831, true, 451860049, 23, 9313708634880),
   (208865, false, 7225, 1, 17742900),
   (208886, false, 48780182, 47, 3204692113392),
   (208923, false, 192027, 1, 36067680),
   (208929, true, 653814264369, 1619, 288799798782878460),
   (208978, true, 6156502, 3, 14545405160),
   (208981, true, 135210707, 1, 1572230100996)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 8 := rfl

end CongruentPoints1050

#print axioms CongruentPoints1050.on_curve
#print axioms CongruentPoints1050.indep
#print axioms CongruentPoints1050.count
