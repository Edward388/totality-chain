/-
  bsd/Rank2Cert301.lean — T39 cycle 673 (goal G385): rank ≥ 2 for 3 of the 10 congruent curves in 60801–61000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert301
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (60819, (true, 10189947, 11, 22499402976), (true, 61875, 1, 2831400)),
   (60970, (true, 583570, 3, 151728200), (true, 226358174, 11, 3403795768632)),
   (60977, (true, 3114223, 1, 5494665960), (true, 1723280832, 29, 71505871917480))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert301

#print axioms Rank2Cert301.on_curve
#print axioms Rank2Cert301.indep
#print axioms Rank2Cert301.count
