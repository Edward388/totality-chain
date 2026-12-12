/-
  bsd/Rank2Cert241.lean — T39 cycle 608 (goal G321): rank ≥ 2 for 3 of the 8 congruent curves in 48801–49000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert241
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (48865, (true, 5951805865, 12, 459169287879275), (true, 3399006601, 67, 197752396481976)),
   (48930, (false, 623294, 23, 20429202304), (true, 66270, 1, 11505600)),
   (48994, (false, 3080162, 33, 93483001088), (false, 9922832, 27, 108080083592))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert241

#print axioms Rank2Cert241.on_curve
#print axioms Rank2Cert241.indep
#print axioms Rank2Cert241.count
