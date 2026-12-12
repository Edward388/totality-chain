/-
  bsd/Rank2Cert1192.lean — T39 cycle 2752 (goal G905): rank ≥ 2 for 2 of the 8 congruent curves in 239001–239200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert1192
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (239057, (false, 17364100, 11, 96401187870), (true, 6156636300049, 475, 15275610664463771532)),
   (239105, (false, 2187441, 5, 8227694748), (true, 12110545, 6, 29645901775))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert1192

#print axioms Rank2Cert1192.on_curve
#print axioms Rank2Cert1192.indep
#print axioms Rank2Cert1192.count
