/-
  bsd/Rank2Cert496.lean — T39 cycle 1154 (goal G766): rank ≥ 2 for 2 of the 7 congruent curves in 99801–100000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert496
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (99834, (true, 30559578, 17, 55679622768), (false, 41748378, 23, 208990789056)),
   (99905, (false, 30276, 1, 16566018), (false, 73984, 1, 18261264))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert496

#print axioms Rank2Cert496.on_curve
#print axioms Rank2Cert496.indep
#print axioms Rank2Cert496.count
