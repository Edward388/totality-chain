/-
  bsd/Rank2Cert391.lean — T39 cycle 914 (goal G609): rank ≥ 2 for 4 of the 9 congruent curves in 78801–79000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert391
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (78873, (true, 7096546081, 90, 595392657166729), (false, 5967557471, 3690, 82960754357622583)),
   (78881, (true, 7270400, 7, 16603844160), (true, 1284429692001481, 121599, 19278727244487396428860)),
   (78937, (false, 14808697, 991, 298322727911160), (true, 82287165217, 828, 17781516141285455)),
   (78995, (true, 93499, 1, 15294468), (false, 234239859, 59, 2204466535236))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 4 := rfl

end Rank2Cert391

#print axioms Rank2Cert391.on_curve
#print axioms Rank2Cert391.indep
#print axioms Rank2Cert391.count
