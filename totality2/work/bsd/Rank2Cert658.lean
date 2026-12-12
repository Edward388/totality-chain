/-
  bsd/Rank2Cert658.lean — T39 cycle 1508 (goal G837): rank ≥ 2 for 3 of the 8 congruent curves in 132201–132400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert658
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (132314, (true, 3211117, 3, 5343886639), (true, 132678, 1, 3577392)),
   (132379, (true, 132613, 1, 2867592), (true, 39328497, 2, 246616231329)),
   (132385, (true, 2878975, 3, 4446955700), (true, 330587356, 1, 6010759116054))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert658

#print axioms Rank2Cert658.on_curve
#print axioms Rank2Cert658.indep
#print axioms Rank2Cert658.count
