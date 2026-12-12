/-
  bsd/Rank2Cert154.lean — T39 cycle 509 (goal G225): rank ≥ 2 for 4 of the 7 congruent curves in 31401–31600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert154
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (31449, (true, 336633, 1, 194460552), (false, 3251072777, 697, 851184489558752)),
   (31490, (false, 647566, 13, 4250716848), (false, 7869915, 149, 1961113364925)),
   (31529, (true, 30961601, 20, 157340122401), (true, 2775709225, 128, 143683460467755)),
   (31595, (true, 39605, 1, 4752600), (true, 61437058225, 882, 13956382201059775))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 4 := rfl

end Rank2Cert154

#print axioms Rank2Cert154.on_curve
#print axioms Rank2Cert154.indep
#print axioms Rank2Cert154.count
