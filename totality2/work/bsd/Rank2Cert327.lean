/-
  bsd/Rank2Cert327.lean — T39 cycle 721 (goal G433): rank ≥ 2 for 3 of the 10 congruent curves in 66001–66200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert327
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (66154, (true, 13064833, 12, 32317590977), (true, 912429433, 6, 27561157314643)),
   (66155, (true, 125438413995, 67, 44426757199877100), (true, 366726521511025, 27384, 6958299006598636739575)),
   (66178, (false, 20396943, 88, 2312689219575), (false, 60301556, 55, 1482341631372))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert327

#print axioms Rank2Cert327.on_curve
#print axioms Rank2Cert327.indep
#print axioms Rank2Cert327.count
