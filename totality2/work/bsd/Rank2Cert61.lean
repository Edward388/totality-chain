/-
  bsd/Rank2Cert61.lean — T39 cycle 404 (goal G122): rank ≥ 2 for 7 of the 11 congruent curves in 12801–13000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert61
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (12833, (true, 77383426336225, 39649, 657185380465160195040), (true, 3795944031780289, 65775, 233847775316818458745712)),
   (12859, (true, 13552, 1, 498036), (true, 11651717, 17, 37695491064)),
   (12889, (true, 43797571343788249, 309120, 9162273740078742581481443), (true, 141187175892841, 90137, 1125225179509651791480)),
   (12929, (true, 3751969, 17, 659664720), (false, 5585551487, 828, 514384096843457)),
   (12930, (true, 178605, 1, 75283425), (true, 9450150, 19, 25259686200)),
   (12937, (false, 314721, 5, 41810208), (true, 28774217, 47, 18002353320)),
   (12994, (false, 12544, 1, 379680), (true, 15842, 1, 1140624))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 7 := rfl

end Rank2Cert61

#print axioms Rank2Cert61.on_curve
#print axioms Rank2Cert61.indep
#print axioms Rank2Cert61.count
