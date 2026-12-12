/-
  bsd/Rank2Cert162.lean — T39 cycle 518 (goal G234): rank ≥ 2 for 6 of the 9 congruent curves in 33001–33200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert162
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (33019, (true, 38637, 1, 3943836), (true, 179771025910262060521, 2065246, 2410346127133575190124141544045)),
   (33051, (true, 35643, 1, 2519208), (false, 550602357, 551, 235099677685608)),
   (33065, (true, 151321, 2, 28599669), (false, 13456, 37, 5250854028)),
   (33155, (true, 616225, 2, 472401225), (true, 1242492001, 174, 25810606186199)),
   (33169, (true, 75872151601, 623, 20595864100098960), (true, 132759277176946225, 1998792, 2928406487530470387141545)),
   (33170, (true, 57245, 1, 11162775), (false, 74241094, 989, 279549744173496))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 6 := rfl

end Rank2Cert162

#print axioms Rank2Cert162.on_curve
#print axioms Rank2Cert162.indep
#print axioms Rank2Cert162.count
