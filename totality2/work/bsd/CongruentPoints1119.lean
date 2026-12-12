/-
  bsd/CongruentPoints1119.lean — T39 goal G897: points for congruent curves in 222601–222800 with Tunnell A = 2B
  (n = 222611, 222662, 222666, 222686, 222695, 222706, 222711, 222729, 222753, 222755, 222767, 222783), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1119
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (222611, true, 641948, 1, 482423922),
   (222662, false, 48400, 1, 47814360),
   (222666, true, 1670998, 1, 2140787152),
   (222686, false, 316878726367, 1216, 50382268716053967),
   (222695, false, 193600, 1, 48424200),
   (222706, false, 7413428, 13, 100469828844),
   (222711, true, 416177595879, 1067, 212902861496149980),
   (222729, true, 120669159, 23, 286164955440),
   (222753, false, 132250256, 95, 23068919727028),
   (222755, true, 717899, 1, 578245668),
   (222767, true, 69707025, 17, 223145025720),
   (222783, false, 221892, 1, 9376290)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 12 := rfl

end CongruentPoints1119

#print axioms CongruentPoints1119.on_curve
#print axioms CongruentPoints1119.indep
#print axioms CongruentPoints1119.count
