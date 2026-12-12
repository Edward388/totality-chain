/-
  bsd/Rank2Cert85.lean — T39 cycle 433 (goal G148): rank ≥ 2 for 6 of the 7 congruent curves in 17601–17800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert85
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (17641, (true, 80063, 1, 22097388), (true, 17324890921, 366, 2259059571545075)),
   (17731, (true, 457436, 5, 76384434), (true, 16649378533225, 3286, 67931049621826550445)),
   (17753, (false, 41984, 5, 90531936), (true, 491996761, 20, 10911843379491)),
   (17754, (true, 6830934, 5, 17815639248), (true, 934626, 5, 795170376)),
   (17777, (true, 36679847719321, 45290, 24070046663321180619), (true, 4254916935025, 13566, 5611598346625376545)),
   (17794, (true, 33282, 1, 5131104), (false, 6975, 4, 23770335))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 6 := rfl

end Rank2Cert85

#print axioms Rank2Cert85.on_curve
#print axioms Rank2Cert85.indep
#print axioms Rank2Cert85.count
