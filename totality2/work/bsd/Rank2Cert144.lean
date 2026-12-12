/-
  bsd/Rank2Cert144.lean — T39 cycle 498 (goal G214): rank ≥ 2 for 3 of the 3 congruent curves in 29401–29600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert144
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (29465, (true, 4402071, 11, 5417482044), (true, 15189330025, 717, 138615275869100)),
   (29523, (false, 14400, 1, 3092760), (true, 138415225, 46, 1453165163515)),
   (29585, (false, 10816, 1, 2863848), (true, 106422682602769, 59946, 49518468596188392047))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert144

#print axioms Rank2Cert144.on_curve
#print axioms Rank2Cert144.indep
#print axioms Rank2Cert144.count
