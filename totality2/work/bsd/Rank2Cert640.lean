/-
  bsd/Rank2Cert640.lean — T39 cycle 1472 (goal G835): rank ≥ 2 for 5 of the 12 congruent curves in 128601–128800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert640
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (128611, (false, 204687, 22, 28162179297), (true, 160053397, 23, 1832825286516)),
   (128643, (true, 790300273, 44, 21085094404745), (true, 1188962113, 72, 33940820730655)),
   (128681, (true, 8292105721, 71, 752773425976440), (false, 150996319, 40, 1719916969329)),
   (128715, (false, 39902415, 38, 1146699626625), (true, 1011090904680685921, 2708178, 364109262349067773063958231)),
   (128785, (false, 848856335, 82, 4988231414175), (true, 159588265225, 951, 43583042342145700))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 5 := rfl

end Rank2Cert640

#print axioms Rank2Cert640.on_curve
#print axioms Rank2Cert640.indep
#print axioms Rank2Cert640.count
