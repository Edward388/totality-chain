/-
  bsd/Rank2Cert363.lean — T39 cycle 835 (goal G545): rank ≥ 2 for 4 of the 8 congruent curves in 73201–73400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert363
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (73209, (true, 457263, 1, 305218188), (true, 3564258236585281, 209103, 93591693959400177852500)),
   (73315, (false, 996611, 15, 16437817088), (true, 1583356, 3, 1811114054)),
   (73370, (true, 1928205, 1, 2675562975), (false, 61364, 53, 51053682084)),
   (73371, (false, 694083, 7, 2938854204), (true, 951122685436729, 81524, 25184365259778406295315))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 4 := rfl

end Rank2Cert363

#print axioms Rank2Cert363.on_curve
#print axioms Rank2Cert363.indep
#print axioms Rank2Cert363.count
