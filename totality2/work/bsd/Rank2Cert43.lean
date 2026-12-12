/-
  bsd/Rank2Cert43.lean — T39 cycle 383 (goal G104): rank ≥ 2 for 6 of the 10 congruent curves in 9201–9400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert43
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (9226, (false, 1973727, 16, 1822448817), (true, 407484350, 107, 7944411263880)),
   (9339, (true, 2642937, 16, 1831555341), (false, 12601872272, 2099, 4396974516013508)),
   (9345, (true, 198025, 2, 86536925), (true, 981225, 4, 960619275)),
   (9347, (true, 14524237, 23, 52046510880), (true, 4589171759230800625, 3623274, 9827570360903712240291992225)),
   (9354, (true, 11532, 1, 724284), (true, 22372566, 23, 103200672960)),
   (9379, (true, 26683587, 1, 137837151144), (true, 702871350381841, 142252, 17942146697898349474695))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 6 := rfl

end Rank2Cert43

#print axioms Rank2Cert43.on_curve
#print axioms Rank2Cert43.indep
#print axioms Rank2Cert43.count
