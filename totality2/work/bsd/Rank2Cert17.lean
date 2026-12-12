/-
  bsd/Rank2Cert17.lean — T39 cycle 345 (goal G75): rank ≥ 2 for 6 of the 8 congruent curves in 4001–4200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert17
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (4002, (true, 4243686, 5, 8739651816), (true, 44566272, 67, 272272068000)),
   (4017, (true, 413751, 5, 258180624), (true, 405520608025, 6206, 238705068789695755)),
   (4121, (false, 2689600, 29, 3584648040), (true, 10700040481, 1265, 871628245236996)),
   (4123, (true, 451612, 9, 204301090), (true, 1721419, 5, 2254498428)),
   (4154, (true, 8978, 1, 754152), (true, 55663600, 109, 192056119080)),
   (4179, (true, 5821347, 23, 12993246504), (true, 51772, 3, 8095094))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 6 := rfl

end Rank2Cert17

#print axioms Rank2Cert17.on_curve
#print axioms Rank2Cert17.indep
#print axioms Rank2Cert17.count
