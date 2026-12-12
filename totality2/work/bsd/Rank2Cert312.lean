/-
  bsd/Rank2Cert312.lean — T39 cycle 685 (goal G397): rank ≥ 2 for 4 of the 8 congruent curves in 63001–63200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert312
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (63035, (false, 929915, 17, 17544244200), (true, 521574284401, 2856, 63287965443773449)),
   (63042, (true, 830053, 3, 551985245), (false, 73225166, 45, 894834709552)),
   (63058, (true, 193714258, 1, 2696139493440), (true, 434324495089, 1530, 269195680777248937)),
   (63145, (true, 42341686688401, 17343, 246246423318510644276), (true, 112339669626921025, 104601, 37652299124136283184284700))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 4 := rfl

end Rank2Cert312

#print axioms Rank2Cert312.on_curve
#print axioms Rank2Cert312.indep
#print axioms Rank2Cert312.count
