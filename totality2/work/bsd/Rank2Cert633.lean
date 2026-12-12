/-
  bsd/Rank2Cert633.lean — T39 cycle 1458 (goal G831): rank ≥ 2 for 3 of the 8 congruent curves in 127201–127400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert633
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (127218, (true, 612157, 1, 468497575), (false, 19394606, 15, 92711423728)),
   (127281, (true, 1151329, 3, 123845660), (true, 515823, 1, 359012808)),
   (127361, (true, 123067533329, 781, 33484647645840300), (true, 153332546929, 1070, 18568671136829217))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert633

#print axioms Rank2Cert633.on_curve
#print axioms Rank2Cert633.indep
#print axioms Rank2Cert633.count
