/-
  bsd/Rank2Cert511.lean — T39 cycle 1188 (goal G772): rank ≥ 2 for 2 of the 8 congruent curves in 102801–103000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert511
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (102810, (true, 3330150, 1, 6074193600), (true, 206494, 1, 81377128)),
   (102986, (false, 2944656, 25, 110336840328), (false, 179114, 7, 2134348320))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert511

#print axioms Rank2Cert511.on_curve
#print axioms Rank2Cert511.indep
#print axioms Rank2Cert511.count
