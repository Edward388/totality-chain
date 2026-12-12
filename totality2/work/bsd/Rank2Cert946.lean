/-
  bsd/Rank2Cert946.lean — T39 cycle 2246 (goal G880): rank ≥ 2 for 2 of the 10 congruent curves in 189801–190000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert946
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (189833, (true, 26323440025, 359, 1575906430294680), (false, 5867929017, 1993, 57758457064366920)),
   (189930, (false, 78650, 3, 478878400), (false, 10048155, 17, 171053903475))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert946

#print axioms Rank2Cert946.on_curve
#print axioms Rank2Cert946.indep
#print axioms Rank2Cert946.count
