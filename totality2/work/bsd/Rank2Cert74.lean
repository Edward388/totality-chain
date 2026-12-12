/-
  bsd/Rank2Cert74.lean — T39 cycle 422 (goal G137): rank ≥ 2 for 5 of the 8 congruent curves in 15401–15600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert74
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (15465, (true, 17340, 1, 1032750), (true, 8673996877225, 19557, 18685221814698472700)),
   (15481, (false, 8281, 1, 1190280), (true, 455779801, 161, 4613912575560)),
   (15515, (true, 18125, 1, 1261500), (true, 6216689835, 437, 430910101437900)),
   (15569, (true, 121198081, 7, 1334243241120), (true, 5635173968339466769, 1934751, 13376354365834262721153070480)),
   (15585, (false, 735, 2, 1689975), (true, 8733473010025, 19311, 19264854108812533100))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 5 := rfl

end Rank2Cert74

#print axioms Rank2Cert74.on_curve
#print axioms Rank2Cert74.indep
#print axioms Rank2Cert74.count
