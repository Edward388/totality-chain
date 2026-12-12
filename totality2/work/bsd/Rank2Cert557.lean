/-
  bsd/Rank2Cert557.lean — T39 cycle 1290 (goal G784): rank ≥ 2 for 3 of the 8 congruent curves in 112001–112200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert557
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (112034, (false, 28922318, 21, 215423587504), (false, 51096122, 2531, 5130126820509768)),
   (112066, (false, 68774274, 25, 109980634224), (true, 2643887513, 98, 124171307305443)),
   (112091, (false, 5887, 4, 137605377), (false, 1005377639, 352, 439217664958275))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert557

#print axioms Rank2Cert557.on_curve
#print axioms Rank2Cert557.indep
#print axioms Rank2Cert557.count
