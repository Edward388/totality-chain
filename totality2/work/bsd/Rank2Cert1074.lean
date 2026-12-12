/-
  bsd/Rank2Cert1074.lean — T39 cycle 2504 (goal G893): rank ≥ 2 for 3 of the 11 congruent curves in 215401–215600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert1074
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (215410, (false, 13994240, 9, 38984514400), (true, 461991199593429025, 837088, 296782444822187159732957775)),
   (215490, (true, 453750, 1, 268983000), (false, 3985350, 7, 19520195400)),
   (215579, (true, 2882268, 1, 4879590162), (false, 3601807, 8, 25276653303))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert1074

#print axioms Rank2Cert1074.on_curve
#print axioms Rank2Cert1074.indep
#print axioms Rank2Cert1074.count
