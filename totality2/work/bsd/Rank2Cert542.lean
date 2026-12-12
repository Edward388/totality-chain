/-
  bsd/Rank2Cert542.lean — T39 cycle 1256 (goal G781): rank ≥ 2 for 3 of the 8 congruent curves in 109001–109200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert542
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (109041, (false, 37582608, 229, 35054588000124), (true, 330902184974089, 46475, 4228172782186887753688)),
   (109065, (true, 11458140, 1, 38783902950), (false, 219615, 4, 811277775)),
   (109130, (true, 7197246, 5, 17867519544), (true, 243670, 1, 107545200))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert542

#print axioms Rank2Cert542.on_curve
#print axioms Rank2Cert542.indep
#print axioms Rank2Cert542.count
