/-
  bsd/Rank2Cert914.lean — T39 cycle 2178 (goal G877): rank ≥ 2 for 3 of the 7 congruent curves in 183401–183600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert914
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (183441, (false, 23893343, 28, 693223257329), (true, 47204883277561, 13473, 229883220538480030940)),
   (183489, (true, 2345201932471225, 113033, 3079406754592018782020), (true, 447640000, 41, 6863751645400)),
   (183570, (false, 890420, 27, 126274912300), (true, 161928150, 19, 1880095228200))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert914

#print axioms Rank2Cert914.on_curve
#print axioms Rank2Cert914.indep
#print axioms Rank2Cert914.count
