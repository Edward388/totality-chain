/-
  bsd/Rank2Cert1101.lean — T39 cycle 2558 (goal G896): rank ≥ 2 for 5 of the 14 congruent curves in 220801–221000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert1101
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (220881, (true, 266603367, 29, 3122458634304), (true, 10957895072401225, 72983, 1140441255241684929589420)),
   (220915, (true, 1085365, 1, 1107072300), (true, 55868035, 11, 366685078500)),
   (220921, (true, 2101764025, 69, 83421758342260), (true, 808401654084025, 24357, 22680709096416055682660)),
   (220922, (true, 32365073, 4, 183024487815), (true, 4244856693025, 1748, 8634409973914931505)),
   (220971, (false, 4938267, 7, 21413033928), (true, 34153040674100569, 393108, 113580132658103502046045))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 5 := rfl

end Rank2Cert1101

#print axioms Rank2Cert1101.on_curve
#print axioms Rank2Cert1101.indep
#print axioms Rank2Cert1101.count
