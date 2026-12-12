/-
  bsd/Rank2Cert12.lean — T39 cycle 336 (goal G70): rank ≥ 2 for 9 of the 13 congruent curves in 3001–3200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert12
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (3003, (true, 7203, 1, 555660), (true, 77077, 3, 20040020)),
   (3026, (true, 5202, 1, 305184), (true, 140777, 2, 52624299)),
   (3081, (true, 243399, 5, 113910732), (false, 3079479, 47, 10650832920)),
   (3090, (true, 63654, 1, 16040808), (true, 5198410, 39, 5064736600)),
   (3099, (true, 1067089, 8, 1083095335), (false, 95056923, 193, 638538539184)),
   (3129, (true, 3751969, 33, 3041981020), (true, 54208, 3, 10784312)),
   (3145, (true, 34225, 3, 3559400), (true, 1075369, 15, 839704528)),
   (3161, (false, 30276, 25, 343718382), (true, 5837990841, 1141, 316391180888700)),
   (3171, (false, 15987, 7, 19541808), (true, 638428, 9, 467010082))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 9 := rfl

end Rank2Cert12

#print axioms Rank2Cert12.on_curve
#print axioms Rank2Cert12.indep
#print axioms Rank2Cert12.count
