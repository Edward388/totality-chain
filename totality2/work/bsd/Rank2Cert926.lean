/-
  bsd/Rank2Cert926.lean — T39 cycle 2202 (goal G878): rank ≥ 2 for 1 of the 6 congruent curves in 185801–186000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert926
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (185946, (true, 24847404, 7, 115229658060), (false, 7864292567, 1406, 32590265329618507))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 1 := rfl

end Rank2Cert926

#print axioms Rank2Cert926.on_curve
#print axioms Rank2Cert926.indep
#print axioms Rank2Cert926.count
