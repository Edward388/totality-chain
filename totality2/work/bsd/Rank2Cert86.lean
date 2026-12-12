/-
  bsd/Rank2Cert86.lean — T39 cycle 436 (goal G151): rank ≥ 2 for 4 of the 8 congruent curves in 17801–18000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert86
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (17810, (true, 1221025, 2, 1346934225), (true, 10979865, 14, 34495075875)),
   (17841, (false, 467856, 29, 10257937740), (true, 2537697, 7, 3795143904)),
   (17906, (true, 21294, 1, 1681680), (false, 7488598718, 1107, 1784862607856896)),
   (17985, (true, 297025, 1, 161581600), (true, 57660, 1, 13154850))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 4 := rfl

end Rank2Cert86

#print axioms Rank2Cert86.on_curve
#print axioms Rank2Cert86.indep
#print axioms Rank2Cert86.count
