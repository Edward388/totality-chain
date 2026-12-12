/-
  bsd/Rank2Cert915.lean — T39 cycle 2180 (goal G877): rank ≥ 2 for 5 of the 7 congruent curves in 183601–183800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert915
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (183610, (true, 240254, 1, 75949608), (true, 72001350, 1, 610955455200)),
   (183651, (true, 184093, 1, 5470192), (true, 61633524121, 214, 15158067511330315)),
   (183666, (true, 183750, 1, 2381400), (false, 404468750, 71, 16749583858000)),
   (183729, (true, 2568657, 1, 4106249784), (true, 43026105113167801, 91316, 8919131335575089349520045)),
   (183770, (true, 449650, 1, 275185800), (false, 25569317551, 2900, 247098856229576793))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 5 := rfl

end Rank2Cert915

#print axioms Rank2Cert915.on_curve
#print axioms Rank2Cert915.indep
#print axioms Rank2Cert915.count
