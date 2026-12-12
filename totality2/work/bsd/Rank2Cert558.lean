/-
  bsd/Rank2Cert558.lean — T39 cycle 1292 (goal G784): rank ≥ 2 for 2 of the 7 congruent curves in 112201–112400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert558
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (112290, (true, 549100, 1, 398291300), (true, 2981510157025, 4212, 3830335531632124975)),
   (112299, (true, 122539857, 32, 468652379481), (true, 47814723, 19, 175309563528))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert558

#print axioms Rank2Cert558.on_curve
#print axioms Rank2Cert558.indep
#print axioms Rank2Cert558.count
