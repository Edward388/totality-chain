/-
  bsd/CongruentPoints856.lean — T39 goal G871: points for congruent curves in 170001–170200 with Tunnell A = 2B
  (n = 170022, 170027, 170033, 170051, 170065, 170085, 170138, 170149, 170185), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints856
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (170022, true, 724722, 1, 599741640),
   (170027, true, 3553225, 4, 4308640635),
   (170033, true, 8430433, 7, 3736819680),
   (170051, true, 10882036489, 90, 1126050924601763),
   (170065, true, 134521415, 19, 1388261002800),
   (170085, true, 27950635, 9, 128572921000),
   (170138, true, 102774742225, 534, 29045881797990535),
   (170149, true, 14681101, 1, 56248218300),
   (170185, true, 31889840057881, 8903, 163180620848820598296)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 9 := rfl

end CongruentPoints856

#print axioms CongruentPoints856.on_curve
#print axioms CongruentPoints856.indep
#print axioms CongruentPoints856.count
