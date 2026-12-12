/-
  bsd/Rank2Cert819.lean — T39 cycle 1960 (goal G859): rank ≥ 2 for 2 of the 5 congruent curves in 164401–164600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert819
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (164410, (false, 6839290, 7, 11133735600), (false, 4198400, 7, 14088124800)),
   (164498, (true, 13424346405625, 4186, 48038606704831917075), (false, 4751861648, 243, 583990401676760))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert819

#print axioms Rank2Cert819.on_curve
#print axioms Rank2Cert819.indep
#print axioms Rank2Cert819.count
