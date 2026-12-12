/-
  bsd/Rank2Cert404.lean — T39 cycle 955 (goal G628): rank ≥ 2 for 5 of the 8 congruent curves in 81401–81600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert404
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (81403, (true, 6640732, 9, 2034320750), (true, 6580235648809, 4700, 16237110560923505877)),
   (81426, (true, 40428009, 4, 256919997195), (true, 396062618793, 46, 249256068706028043)),
   (81481, (true, 173417, 1, 63748776), (true, 1251340855865109529, 2656204, 1243326701944567254924162045)),
   (81489, (true, 68916303, 29, 60315261732), (true, 1605828787369, 2489, 1931753275530916220)),
   (81490, (true, 25798329, 14, 102902212083), (true, 71829710008081, 29680, 21539178568010891271))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 5 := rfl

end Rank2Cert404

#print axioms Rank2Cert404.on_curve
#print axioms Rank2Cert404.indep
#print axioms Rank2Cert404.count
