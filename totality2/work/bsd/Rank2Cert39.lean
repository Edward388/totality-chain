/-
  bsd/Rank2Cert39.lean — T39 cycle 379 (goal G100): rank ≥ 2 for 6 of the 9 congruent curves in 8401–8600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert39
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (8515, (true, 34385, 2, 874575), (true, 110453199025, 812, 36661116370389225)),
   (8547, (true, 34225, 2, 294335), (true, 2213673, 4, 3287304405)),
   (8554, (true, 270494, 5, 86145528), (true, 2814266, 11, 4390254960)),
   (8555, (true, 34225, 2, 108225), (true, 238918849, 106, 3380894910393)),
   (8571, (true, 60777003, 71, 333230598792), (true, 729696935437446001, 8737716, 275809153640303544432621065)),
   (8593, (true, 61104128849569, 8755, 477617909248631367372), (true, 126118854617587225, 1674287, 43964334167458280878606260))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 6 := rfl

end Rank2Cert39

#print axioms Rank2Cert39.on_curve
#print axioms Rank2Cert39.indep
#print axioms Rank2Cert39.count
