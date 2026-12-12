/-
  bsd/Rank2Cert431.lean — T39 cycle 1012 (goal G664): rank ≥ 2 for 5 of the 10 congruent curves in 86801–87000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert431
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (86835, (false, 557949, 11, 7837259724), (true, 91035, 1, 8246700)),
   (86905, (true, 65364975, 11, 521583449400), (true, 4864365025, 141, 317143470831200)),
   (86946, (true, 619458, 1, 482722128), (true, 89573942850, 929, 14640085945663920)),
   (86955, (false, 1093455, 4, 899541225), (true, 403155, 1, 249956100)),
   (86970, (true, 11636586, 11, 16942869216), (false, 3346395, 7, 4826855475))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 5 := rfl

end Rank2Cert431

#print axioms Rank2Cert431.on_curve
#print axioms Rank2Cert431.indep
#print axioms Rank2Cert431.count
