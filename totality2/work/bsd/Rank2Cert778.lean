/-
  bsd/Rank2Cert778.lean — T39 cycle 1788 (goal G855): rank ≥ 2 for 3 of the 8 congruent curves in 156201–156400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert778
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (156210, (true, 161290, 1, 16129000), (true, 670547046, 23, 17231408504856)),
   (156377, (true, 25260992, 11, 84115126200), (true, 137294158313, 109, 50867257075578060)),
   (156385, (false, 2030625, 13, 37550089500), (true, 2017282217647225, 68679, 84330078155855133562700))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert778

#print axioms Rank2Cert778.on_curve
#print axioms Rank2Cert778.indep
#print axioms Rank2Cert778.count
