/-
  bsd/Rank2Cert25.lean — T39 cycle 357 (goal G83): rank ≥ 2 for 3 of the 7 congruent curves in 5601–5800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert25
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (5610, (true, 69360, 1, 18207000), (true, 24684, 1, 3776652)),
   (5738, (true, 93100, 1, 28352940), (false, 4750593031, 950, 142078120114797)),
   (5794, (true, 8544355763329, 8854, 24940461176700865185), (false, 50783042, 2161, 192817574695152))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert25

#print axioms Rank2Cert25.on_curve
#print axioms Rank2Cert25.indep
#print axioms Rank2Cert25.count
