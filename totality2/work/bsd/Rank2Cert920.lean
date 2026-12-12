/-
  bsd/Rank2Cert920.lean — T39 cycle 2190 (goal G878): rank ≥ 2 for 2 of the 5 congruent curves in 184601–184800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert920
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (184611, (false, 153503525, 237, 128459388902320), (true, 3929577, 2, 7650886419)),
   (184705, (true, 12390196105, 47, 1378420319558100), (true, 23185848361, 354, 205618551400691))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert920

#print axioms Rank2Cert920.on_curve
#print axioms Rank2Cert920.indep
#print axioms Rank2Cert920.count
