/-
  bsd/Rank2Cert942.lean — T39 cycle 2238 (goal G880): rank ≥ 2 for 3 of the 9 congruent curves in 189001–189200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert942
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (189051, (true, 345507, 1, 169989444), (true, 68991610444576681, 367288, 16837950893334006737686805)),
   (189105, (true, 3243601, 4, 2105097049), (false, 9896145, 47, 1313741293200)),
   (189145, (true, 1801855, 3, 792816200), (false, 6808012911, 250, 797414853936687))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert942

#print axioms Rank2Cert942.on_curve
#print axioms Rank2Cert942.indep
#print axioms Rank2Cert942.count
