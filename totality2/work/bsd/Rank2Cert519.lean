/-
  bsd/Rank2Cert519.lean — T39 cycle 1206 (goal G779): rank ≥ 2 for 3 of the 10 congruent curves in 104401–104600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert519
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (104531, (true, 1246588, 3, 913161158), (true, 51145525, 3, 365710961960)),
   (104538, (true, 720762, 1, 605440080), (false, 37582608, 103, 6795048922200)),
   (104585, (false, 74529, 1, 20030556), (true, 3766335897025, 5648, 3391912813973658975))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert519

#print axioms Rank2Cert519.on_curve
#print axioms Rank2Cert519.indep
#print axioms Rank2Cert519.count
