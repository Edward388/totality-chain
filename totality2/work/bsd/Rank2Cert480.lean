/-
  bsd/Rank2Cert480.lean — T39 cycle 1120 (goal G735): rank ≥ 2 for 4 of the 10 congruent curves in 96601–96800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert480
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (96635, (false, 26411, 3, 141276212), (true, 439332579, 65, 3400359777108)),
   (96657, (true, 33989337393, 274, 6121862832641985), (true, 257754158673, 1094, 116940505556872305)),
   (96690, (false, 93750, 1, 7245000), (true, 204490, 1, 81481400)),
   (96730, (true, 4970970, 7, 3340724400), (true, 36880563805969, 16870, 149044145532066929703))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 4 := rfl

end Rank2Cert480

#print axioms Rank2Cert480.on_curve
#print axioms Rank2Cert480.indep
#print axioms Rank2Cert480.count
