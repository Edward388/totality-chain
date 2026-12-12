/-
  bsd/Rank2Cert902.lean — T39 cycle 2152 (goal G876): rank ≥ 2 for 2 of the 6 congruent curves in 181001–181200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert902
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (181034, (true, 502768, 1, 332581032), (true, 7687134, 5, 17227603848)),
   (181041, (true, 207088, 1, 45755612), (true, 67586407161, 145, 17542811468443716))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert902

#print axioms Rank2Cert902.on_curve
#print axioms Rank2Cert902.indep
#print axioms Rank2Cert902.count
