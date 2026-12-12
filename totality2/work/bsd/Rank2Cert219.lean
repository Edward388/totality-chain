/-
  bsd/Rank2Cert219.lean — T39 cycle 583 (goal G297): rank ≥ 2 for 3 of the 8 congruent curves in 44401–44600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert219
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (44426, (true, 4318537, 6, 8336270501), (true, 967620440329, 948, 951015365104187035)),
   (44489, (true, 9167990681161, 2832, 27738443008957033925), (true, 396427097, 89, 3615302821416)),
   (44545, (false, 10286271, 16, 15788164833), (true, 55858959025, 902, 10046028901437825))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert219

#print axioms Rank2Cert219.on_curve
#print axioms Rank2Cert219.indep
#print axioms Rank2Cert219.count
