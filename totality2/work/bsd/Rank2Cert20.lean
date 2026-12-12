/-
  bsd/Rank2Cert20.lean — T39 cycle 348 (goal G78): rank ≥ 2 for 8 of the 12 congruent curves in 4601–4800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert20
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (4633, (true, 7225, 1, 471240), (true, 25625, 1, 4034400)),
   (4634, (true, 219122, 1, 102549096), (false, 3699703, 46, 17466562491)),
   (4641, (true, 48841, 1, 10745020), (true, 7497, 1, 509796)),
   (4674, (true, 6498, 1, 363888), (true, 1198881, 16, 81923535)),
   (4705, (true, 18361225, 38, 73093594275), (true, 316336140077281, 80666, 5599892520190001726121)),
   (4731, (false, 14881275, 271, 1339099652520), (true, 392673, 8, 156676527)),
   (4747, (false, 36978143, 216, 1327883656015), (true, 142458688969, 1370, 53663918198851203)),
   (4794, (true, 5202, 1, 145656), (true, 17603568, 37, 68533624152))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 8 := rfl

end Rank2Cert20

#print axioms Rank2Cert20.on_curve
#print axioms Rank2Cert20.indep
#print axioms Rank2Cert20.count
