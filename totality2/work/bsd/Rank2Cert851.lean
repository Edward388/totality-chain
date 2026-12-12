/-
  bsd/Rank2Cert851.lean — T39 cycle 2042 (goal G871): rank ≥ 2 for 3 of the 7 congruent curves in 170801–171000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert851
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (170833, (true, 61295051233, 174, 15121207222877015), (true, 57229225, 16, 279248653035)),
   (170913, (true, 174087, 1, 13806900), (true, 1667307867834903121, 3060605, 601134475634381955913908956)),
   (170969, (true, 1660894605049, 127, 2140486598336561160), (true, 5480378270798929, 49797, 404494281607508648438120))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert851

#print axioms Rank2Cert851.on_curve
#print axioms Rank2Cert851.indep
#print axioms Rank2Cert851.count
