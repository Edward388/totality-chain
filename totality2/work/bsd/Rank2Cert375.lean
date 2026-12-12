/-
  bsd/Rank2Cert375.lean — T39 cycle 873 (goal G582): rank ≥ 2 for 3 of the 6 congruent curves in 75601–75800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert375
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (75610, (true, 82810, 1, 9718800), (true, 238050087804405361, 767382, 114095836993086519341764841)),
   (75665, (false, 75625, 1, 676500), (true, 3578245140625, 6004, 4381137081081245625)),
   (75777, (false, 1010025, 61, 283374230040), (true, 3449247100, 173, 152628714453410))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert375

#print axioms Rank2Cert375.on_curve
#print axioms Rank2Cert375.indep
#print axioms Rank2Cert375.count
