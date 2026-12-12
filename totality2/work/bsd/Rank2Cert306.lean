/-
  bsd/Rank2Cert306.lean — T39 cycle 678 (goal G390): rank ≥ 2 for 4 of the 6 congruent curves in 61801–62000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert306
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (61899, (true, 578163, 1, 437091228), (true, 11373655900, 321, 1004295516432110)),
   (61937, (true, 15917809, 15, 30689535752), (true, 1388680225, 68, 50636672913615)),
   (61945, (true, 68424508945, 522, 17345414124241775), (true, 180470480111057929, 82093, 76666934522859728165491308)),
   (61977, (true, 374229025, 12, 7237401522895), (true, 600037297, 92, 7136085349225))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 4 := rfl

end Rank2Cert306

#print axioms Rank2Cert306.on_curve
#print axioms Rank2Cert306.indep
#print axioms Rank2Cert306.count
