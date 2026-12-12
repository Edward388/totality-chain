/-
  bsd/Rank2Cert158.lean — T39 cycle 513 (goal G229): rank ≥ 2 for 3 of the 3 congruent curves in 32201–32400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert158
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (32330, (true, 394426, 3, 167236624), (true, 28805912004072025, 938468, 740315964673886949272925)),
   (32331, (false, 736164, 5, 286334334), (true, 10677477704881, 16218, 21099369512653860545)),
   (32385, (true, 3433609, 3, 6339513248), (true, 277440, 1, 145135800))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert158

#print axioms Rank2Cert158.on_curve
#print axioms Rank2Cert158.indep
#print axioms Rank2Cert158.count
