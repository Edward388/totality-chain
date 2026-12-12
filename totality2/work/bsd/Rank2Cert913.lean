/-
  bsd/Rank2Cert913.lean — T39 cycle 2176 (goal G877): rank ≥ 2 for 3 of the 9 congruent curves in 183201–183400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert913
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (183241, (false, 55223, 1, 41058864), (true, 26071856127, 53, 4208945216644656)),
   (183274, (true, 314678, 1, 143493168), (false, 6199011, 31, 438244307865)),
   (183305, (false, 152100, 1, 39898950), (true, 332145, 1, 159630900))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert913

#print axioms Rank2Cert913.on_curve
#print axioms Rank2Cert913.indep
#print axioms Rank2Cert913.count
