/-
  bsd/Rank2Cert702.lean — T39 cycle 1596 (goal G842): rank ≥ 2 for 2 of the 6 congruent curves in 141001–141200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert702
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (141105, (true, 3949905, 1, 7845175800), (false, 226913745, 97, 19705100081400)),
   (141122, (true, 79731742609, 610, 16941364741522023), (true, 134632426246344202801, 11190390, 1548640380459994187881563992951))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert702

#print axioms Rank2Cert702.on_curve
#print axioms Rank2Cert702.indep
#print axioms Rank2Cert702.count
