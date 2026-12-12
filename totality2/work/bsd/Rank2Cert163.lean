/-
  bsd/Rank2Cert163.lean — T39 cycle 519 (goal G235): rank ≥ 2 for 7 of the 13 congruent curves in 33201–33400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert163
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (33218, (false, 4418, 1, 2188320), (true, 1231646180263489, 103800, 41359149895326558236513)),
   (33258, (true, 93750, 1, 26838000), (true, 324826107934, 2795, 111114786516710248)),
   (33299, (false, 271663, 4, 238882791), (true, 337747, 3, 90516196)),
   (33306, (true, 628849, 2, 487357975), (true, 99372, 1, 29513484)),
   (33321, (true, 249658332, 13, 3943742873994), (true, 528862009, 77, 11281780411460)),
   (33361, (false, 99937, 7, 515804568), (true, 1556632398380761, 160765, 51133402146484652196384)),
   (33371, (true, 65774513, 4, 533423509143), (true, 49750855011, 1195, 3187217587509384))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 7 := rfl

end Rank2Cert163

#print axioms Rank2Cert163.on_curve
#print axioms Rank2Cert163.indep
#print axioms Rank2Cert163.count
