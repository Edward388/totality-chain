/-
  bsd/Rank2Cert156.lean — T39 cycle 511 (goal G227): rank ≥ 2 for 5 of the 9 congruent curves in 31801–32000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert156
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (31809, (true, 34983, 1, 2723292), (true, 228538495249, 333, 109241413952078620)),
   (31857, (true, 81165609, 10, 730673406477), (false, 5552384, 15, 10681504336)),
   (31858, (false, 41616, 5, 162253848), (true, 11477074, 15, 30366006832)),
   (31930, (true, 4296645, 1, 8905990275), (false, 4642839, 14, 9042174891)),
   (31993, (true, 139932, 1, 50958570), (true, 1599773208037225, 50082, 63905845695937548880915))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 5 := rfl

end Rank2Cert156

#print axioms Rank2Cert156.on_curve
#print axioms Rank2Cert156.indep
#print axioms Rank2Cert156.count
