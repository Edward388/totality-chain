/-
  bsd/Rank2Cert271.lean — T39 cycle 640 (goal G353): rank ≥ 2 for 3 of the 6 congruent curves in 54801–55000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert271
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (54834, (false, 467856, 5, 881362728), (true, 57798, 1, 4392648)),
   (54881, (true, 894616773921025, 121072, 11705853882809793736065), (true, 174935567195041, 47967, 1601304376931596373120)),
   (54969, (true, 14326177, 16, 10167737329), (true, 75700368769, 432, 20635840487700415))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert271

#print axioms Rank2Cert271.on_curve
#print axioms Rank2Cert271.indep
#print axioms Rank2Cert271.count
