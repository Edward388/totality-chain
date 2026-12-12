/-
  bsd/CongruentPoints1199.lean — T39 goal G905: points for congruent curves in 238601–238800 with Tunnell A = 2B
  (n = 238602, 238611, 238614, 238641, 238654, 238661, 238686, 238745, 238753, 238754, 238773, 238791, 238799), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1199
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (238602, false, 192027, 1, 62059635),
   (238611, false, 43923, 1, 49153104),
   (238614, true, 26651132245545025, 307092, 2331217285239262815751265),
   (238641, true, 151059753, 11, 1822384860192),
   (238654, true, 23844850, 3, 115963891120),
   (238661, true, 697166551225, 1396, 433633314878953005),
   (238686, false, 235298, 1, 19438496),
   (238745, true, 425632284025, 993, 231344471961530200),
   (238753, false, 1153673, 3, 1947124520),
   (238754, true, 282796, 1, 80596860),
   (238773, true, 23067900, 7, 95484958470),
   (238791, true, 15897343, 3, 62803176128),
   (238799, true, 1630729, 2, 1687804515)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 13 := rfl

end CongruentPoints1199

#print axioms CongruentPoints1199.on_curve
#print axioms CongruentPoints1199.indep
#print axioms CongruentPoints1199.count
