/-
  bsd/Rank2Cert852.lean — T39 cycle 2044 (goal G871): rank ≥ 2 for 3 of the 7 congruent curves in 171001–171200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert852
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (171105, (true, 95989905, 7, 936861472800), (false, 3864729, 43, 621908838144)),
   (171145, (true, 2761329975625, 1617, 4527917081606269000), (true, 29115130974349225, 411432, 494070008128007408744725)),
   (171186, (false, 1685268, 31, 213551845884), (false, 1467453566, 115, 66039716613248))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert852

#print axioms Rank2Cert852.on_curve
#print axioms Rank2Cert852.indep
#print axioms Rank2Cert852.count
