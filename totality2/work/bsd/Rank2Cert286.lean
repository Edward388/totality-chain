/-
  bsd/Rank2Cert286.lean — T39 cycle 656 (goal G368): rank ≥ 2 for 2 of the 7 congruent curves in 57801–58000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert286
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (57930, (true, 1507005, 1, 1848633975), (false, 28123350, 79, 1911495646800)),
   (57939, (true, 504525, 1, 355992840), (true, 162288813, 49, 1064749260168))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert286

#print axioms Rank2Cert286.on_curve
#print axioms Rank2Cert286.indep
#print axioms Rank2Cert286.count
