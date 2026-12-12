/-
  bsd/Rank2Cert1173.lean — T39 cycle 2714 (goal G903): rank ≥ 2 for 2 of the 7 congruent curves in 235201–235400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert1173
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (235235, (true, 84196035, 17, 455781202800), (true, 6711835, 3, 16500788200)),
   (235290, (true, 17442150, 1, 72838418400), (true, 19842790, 9, 24605059600))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert1173

#print axioms Rank2Cert1173.on_curve
#print axioms Rank2Cert1173.indep
#print axioms Rank2Cert1173.count
