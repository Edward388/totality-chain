/-
  bsd/Rank2Cert229.lean — T39 cycle 594 (goal G308): rank ≥ 2 for 4 of the 10 congruent curves in 46401–46600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert229
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (46434, (true, 142572, 1, 50898204), (false, 214775, 6, 768273605)),
   (46506, (true, 272322, 1, 140022216), (true, 68694, 1, 13250880)),
   (46515, (true, 47099760, 11, 320925989700), (true, 57972915, 29, 325764539100)),
   (46561, (false, 32400, 1, 6019020), (true, 821918957618641, 45309, 23403813337293953928940))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 4 := rfl

end Rank2Cert229

#print axioms Rank2Cert229.on_curve
#print axioms Rank2Cert229.indep
#print axioms Rank2Cert229.count
