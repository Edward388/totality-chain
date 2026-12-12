/-
  bsd/Rank2Cert513.lean — T39 cycle 1192 (goal G772): rank ≥ 2 for 6 of the 9 congruent curves in 103201–103400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert513
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (103306, (true, 3627134, 5, 4850326152), (false, 26057458, 103, 5592979594104)),
   (103361, (true, 1304726641, 87, 37715870740760), (true, 1717916891913121, 28720, 71116070754011585892081)),
   (103362, (false, 1983750, 7, 6563514600), (true, 190299286, 25, 2469267837784)),
   (103379, (true, 2367571, 1, 3639486480), (true, 12335908032839689, 336260, 437814710130006998175387)),
   (103394, (false, 98192, 1, 10147368), (false, 3503394, 7, 6850062960)),
   (103395, (true, 3129361, 2, 5487280559), (true, 38166541, 19, 49223933164))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 6 := rfl

end Rank2Cert513

#print axioms Rank2Cert513.on_curve
#print axioms Rank2Cert513.indep
#print axioms Rank2Cert513.count
