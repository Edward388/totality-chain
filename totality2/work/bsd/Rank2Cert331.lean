/-
  bsd/Rank2Cert331.lean — T39 cycle 733 (goal G446): rank ≥ 2 for 2 of the 7 congruent curves in 66801–67000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert331
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (66810, (false, 31147215, 128, 6106538921175), (true, 3500844, 7, 2321059572)),
   (66890, (true, 106090, 1, 26821200), (true, 29979214221785139529, 9394462, 160932048328967902693365599067))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert331

#print axioms Rank2Cert331.on_curve
#print axioms Rank2Cert331.indep
#print axioms Rank2Cert331.count
