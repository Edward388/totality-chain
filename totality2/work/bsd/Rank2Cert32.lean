/-
  bsd/Rank2Cert32.lean — T39 cycle 371 (goal G93): rank ≥ 2 for 2 of the 2 congruent curves in 7001–7200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert32
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (7001, (true, 518268968281, 1009, 373071209065760520), (true, 708215163062592025, 5646592, 565623769503900690285756285)),
   (7170, (true, 999045, 1, 998542125), (true, 7350, 1, 138600))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert32

#print axioms Rank2Cert32.on_curve
#print axioms Rank2Cert32.indep
#print axioms Rank2Cert32.count
