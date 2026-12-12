/-
  bsd/Rank2Cert529.lean — T39 cycle 1228 (goal G780): rank ≥ 2 for 3 of the 7 congruent curves in 106401–106600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert529
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (106426, (false, 499400703, 148, 50885501309439), (true, 36746822493, 83, 7042765505779527)),
   (106465, (true, 131209456, 33, 703670010596), (true, 1330573785025, 2517, 1323012659159060900)),
   (106491, (false, 2616789, 5, 792686916), (true, 855393, 2, 686062377))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert529

#print axioms Rank2Cert529.on_curve
#print axioms Rank2Cert529.indep
#print axioms Rank2Cert529.count
