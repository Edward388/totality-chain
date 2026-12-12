/-
  bsd/Rank2Cert71.lean — T39 cycle 419 (goal G134): rank ≥ 2 for 4 of the 8 congruent curves in 14801–15000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert71
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (14818, (true, 310000, 1, 172403400), (true, 54434078, 23, 397425701520)),
   (14835, (true, 31740, 1, 4999050), (true, 3189525, 13, 3521235600)),
   (14890, (true, 22090, 1, 2425200), (true, 6363284329418809, 46296, 507594060488510800471277)),
   (14915, (true, 468331, 1, 320338404), (true, 13934103812268025, 679684, 1429649864608258341955725))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 4 := rfl

end Rank2Cert71

#print axioms Rank2Cert71.on_curve
#print axioms Rank2Cert71.indep
#print axioms Rank2Cert71.count
