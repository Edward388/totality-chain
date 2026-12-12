/-
  bsd/Rank2Cert63.lean — T39 cycle 406 (goal G124): rank ≥ 2 for 6 of the 13 congruent curves in 13201–13400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert63
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (13202, (true, 826898, 7, 468361200), (true, 13248, 1, 126960)),
   (13258, (false, 8485407, 64, 156245205585), (true, 10275115725, 317, 1032757518390465)),
   (13299, (false, 11892243, 31, 16142438664), (false, 33813, 7, 119666196)),
   (13345, (true, 24649, 1, 3253668), (false, 51984, 25, 1901625564)),
   (13362, (true, 2625633, 4, 4240397295), (true, 966990226, 145, 28772971326224)),
   (13395, (false, 11265005, 29, 219596300), (true, 12129619, 3, 42242468428))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 6 := rfl

end Rank2Cert63

#print axioms Rank2Cert63.on_curve
#print axioms Rank2Cert63.indep
#print axioms Rank2Cert63.count
