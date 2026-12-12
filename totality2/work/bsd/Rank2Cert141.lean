/-
  bsd/Rank2Cert141.lean — T39 cycle 494 (goal G211): rank ≥ 2 for 7 of the 11 congruent curves in 28801–29000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert141
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (28826, (false, 89383, 2, 21777021), (true, 55738, 1, 11262672)),
   (28866, (true, 1441602, 7, 334451664), (false, 2403392, 11, 3929072912)),
   (28897, (true, 87479100, 49, 498330525090), (true, 4805148964225, 1086, 10532933924676706585)),
   (28905, (true, 1050625, 6, 148558375), (true, 39940929, 2, 252420965433)),
   (28914, (true, 3669708, 11, 2121615468), (true, 9517525, 13, 25196695685)),
   (28938, (true, 80613, 1, 21362445), (false, 58746896, 255, 14415495616808)),
   (28946, (true, 30258, 1, 1533072), (false, 1388096, 7, 343327440))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 7 := rfl

end Rank2Cert141

#print axioms Rank2Cert141.on_curve
#print axioms Rank2Cert141.indep
#print axioms Rank2Cert141.count
