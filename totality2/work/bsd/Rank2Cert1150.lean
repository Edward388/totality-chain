/-
  bsd/Rank2Cert1150.lean — T39 cycle 2656 (goal G901): rank ≥ 2 for 3 of the 12 congruent curves in 230601–230800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert1150
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (230601, (true, 698992, 1, 551679436), (true, 241384816, 5, 3749220861364)),
   (230633, (false, 153664, 5, 2259400584), (false, 22502025, 529, 306156558467760)),
   (230795, (true, 310005, 1, 115237200), (false, 4426955, 17, 140029039800))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert1150

#print axioms Rank2Cert1150.on_curve
#print axioms Rank2Cert1150.indep
#print axioms Rank2Cert1150.count
