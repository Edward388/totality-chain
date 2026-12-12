/-
  bsd/Rank2Cert320.lean — T39 cycle 701 (goal G414): rank ≥ 2 for 5 of the 8 congruent curves in 64601–64800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert320
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (64610, (true, 82810, 1, 14905800), (false, 142814, 15, 5493469184)),
   (64722, (false, 10932843, 13, 1112383845), (true, 141772, 1, 47493620)),
   (64770, (true, 16516350, 1, 67122446400), (false, 21192072551, 2254, 47804188661318557)),
   (64779, (true, 68403, 1, 5745852), (false, 5889389429, 401, 659355523001560)),
   (64785, (true, 380689, 1, 231458912), (false, 9345629279, 743, 3337323935987944))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 5 := rfl

end Rank2Cert320

#print axioms Rank2Cert320.on_curve
#print axioms Rank2Cert320.indep
#print axioms Rank2Cert320.count
