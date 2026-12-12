/-
  bsd/Rank2Cert143.lean — T39 cycle 497 (goal G213): rank ≥ 2 for 7 of the 12 congruent curves in 29201–29400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert143
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (29211, (true, 3905643, 11, 3283902972), (true, 1041859, 5, 758473352)),
   (29233, (true, 255025, 1, 127938720), (true, 83025, 1, 22390920)),
   (29265, (false, 45990015, 151, 4514401935000), (true, 105370225, 53, 676646422300)),
   (29274, (true, 485809, 4, 89874665), (true, 30258, 1, 1331352)),
   (29281, (true, 58081, 1, 12088560), (true, 18242063, 23, 41154094128)),
   (29289, (true, 21996039, 7, 102941462520), (false, 731991, 5, 15836652)),
   (29370, (true, 356445, 1, 212084775), (true, 3136716, 1, 5555124036))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 7 := rfl

end Rank2Cert143

#print axioms Rank2Cert143.on_curve
#print axioms Rank2Cert143.indep
#print axioms Rank2Cert143.count
