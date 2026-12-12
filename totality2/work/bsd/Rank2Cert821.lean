/-
  bsd/Rank2Cert821.lean — T39 cycle 1964 (goal G859): rank ≥ 2 for 2 of the 8 congruent curves in 164801–165000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert821
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (164905, (true, 92181895, 21, 543873180500), (true, 1154182780, 21, 39133445338450)),
   (164985, (false, 88935, 1, 41441400), (true, 853734358125289, 46695, 22622387328617145614288))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert821

#print axioms Rank2Cert821.on_curve
#print axioms Rank2Cert821.indep
#print axioms Rank2Cert821.count
