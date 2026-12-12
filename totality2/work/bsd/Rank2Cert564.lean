/-
  bsd/Rank2Cert564.lean — T39 cycle 1304 (goal G784): rank ≥ 2 for 5 of the 10 congruent curves in 113401–113600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert564
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (113451, (false, 85293, 1, 21847644), (false, 8466237, 19, 116594372232)),
   (113505, (true, 231945, 1, 97416900), (true, 3200841, 2, 5668689411)),
   (113529, (false, 2223081, 5, 2630857572), (true, 786396, 1, 690062490)),
   (113570, (true, 2302929, 4, 2146961433), (true, 121638841, 32, 393245711661)),
   (113594, (true, 1122833, 2, 1088025177), (true, 15215850, 11, 25459836480))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 5 := rfl

end Rank2Cert564

#print axioms Rank2Cert564.on_curve
#print axioms Rank2Cert564.indep
#print axioms Rank2Cert564.count
