/-
  bsd/Rank2Cert62.lean — T39 cycle 405 (goal G123): rank ≥ 2 for 3 of the 7 congruent curves in 13001–13200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert62
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (13019, (true, 334839294409, 3306, 175390168019800195), (true, 979872732, 97, 30432255307566)),
   (13065, (true, 319225, 3, 167680700), (true, 15600, 1, 1064700)),
   (13195, (true, 243049, 2, 116963757), (true, 122525, 1, 42638700))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert62

#print axioms Rank2Cert62.on_curve
#print axioms Rank2Cert62.indep
#print axioms Rank2Cert62.count
