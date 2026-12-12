/-
  bsd/Rank2Cert225.lean — T39 cycle 590 (goal G304): rank ≥ 2 for 2 of the 6 congruent curves in 45601–45800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert225
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (45746, (false, 42618896, 51, 725235036920), (true, 50723576514, 1003, 4803868560338640)),
   (45771, (true, 53067, 1, 6186096), (false, 1478979, 35, 68164201944))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert225

#print axioms Rank2Cert225.on_curve
#print axioms Rank2Cert225.indep
#print axioms Rank2Cert225.count
