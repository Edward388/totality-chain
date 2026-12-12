/-
  bsd/Rank2Cert49.lean — T39 cycle 390 (goal G110): rank ≥ 2 for 5 of the 7 congruent curves in 10401–10600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert49
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (10434, (true, 16428, 1, 1626372), (false, 1406663, 14, 1760597299)),
   (10489, (true, 537289, 7, 114787800), (false, 9216, 5, 25158048)),
   (10491, (true, 940693, 9, 391328288), (true, 85047473641, 2074, 21022883246421485)),
   (10505, (true, 2006455, 13, 1324260300), (true, 77697261306025, 69778, 515537082987218606925)),
   (10545, (true, 34225, 1, 6023600), (true, 10534455, 31, 9340550100))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 5 := rfl

end Rank2Cert49

#print axioms Rank2Cert49.on_curve
#print axioms Rank2Cert49.indep
#print axioms Rank2Cert49.count
