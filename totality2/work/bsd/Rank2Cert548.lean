/-
  bsd/Rank2Cert548.lean — T39 cycle 1270 (goal G782): rank ≥ 2 for 2 of the 7 congruent curves in 110201–110400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert548
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (110290, (true, 994077841, 62, 28348991649561), (false, 59245229810, 1847, 90436666479837600)),
   (110346, (true, 722454, 1, 606861360), (true, 20438973, 11, 69962209623))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert548

#print axioms Rank2Cert548.on_curve
#print axioms Rank2Cert548.indep
#print axioms Rank2Cert548.count
