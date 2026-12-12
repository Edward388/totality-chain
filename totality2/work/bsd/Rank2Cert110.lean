/-
  bsd/Rank2Cert110.lean — T39 cycle 461 (goal G178): rank ≥ 2 for 3 of the 5 congruent curves in 22601–22800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert110
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (22649, (true, 2100464, 5, 2931502812), (false, 284874975, 206, 15493293893385)),
   (22705, (true, 5426495, 7, 12372408600), (true, 103111128553225, 4262, 1047019659294511674525)),
   (22715, (false, 996611, 1257, 35829944423812), (true, 26019, 1, 2046828))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert110

#print axioms Rank2Cert110.on_curve
#print axioms Rank2Cert110.indep
#print axioms Rank2Cert110.count
