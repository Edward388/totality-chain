/-
  bsd/Rank2Cert933.lean — T39 cycle 2216 (goal G879): rank ≥ 2 for 2 of the 3 congruent curves in 187201–187400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert933
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (187233, (true, 69075633, 7, 569013496920), (true, 35902925529025, 13279, 84530600888035064120)),
   (187241, (true, 1530913764601, 1319, 1850822358433568520), (true, 13870853814118921, 104200, 1615992321581779117898469))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert933

#print axioms Rank2Cert933.on_curve
#print axioms Rank2Cert933.indep
#print axioms Rank2Cert933.count
