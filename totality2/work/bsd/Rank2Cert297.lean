/-
  bsd/Rank2Cert297.lean — T39 cycle 669 (goal G381): rank ≥ 2 for 3 of the 7 congruent curves in 60001–60200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert297
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (60065, (true, 555025, 3, 93706100), (true, 33945829953025, 17516, 166096461969606737025)),
   (60114, (true, 4027122, 1, 8080603344), (false, 8376819728, 5251, 151702836787297144)),
   (60130, (true, 108045, 1, 29506575), (false, 413853566, 183, 40090868316352))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert297

#print axioms Rank2Cert297.on_curve
#print axioms Rank2Cert297.indep
#print axioms Rank2Cert297.count
