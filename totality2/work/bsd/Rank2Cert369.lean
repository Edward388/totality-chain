/-
  bsd/Rank2Cert369.lean — T39 cycle 855 (goal G564): rank ≥ 2 for 5 of the 8 congruent curves in 74401–74600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert369
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (74451, (true, 9795747, 11, 12041580564), (true, 96564741, 25, 831479722164)),
   (74465, (true, 1974025, 1, 2771531100), (true, 450569850025, 2376, 108839819645528725)),
   (74490, (true, 82810, 1, 10410400), (false, 183551, 12, 4594891393)),
   (74497, (true, 25068528, 7, 124176497220), (true, 5880625, 7, 11180452800)),
   (74555, (true, 112995, 1, 28541700), (true, 127358504195, 997, 36963768301418400))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 5 := rfl

end Rank2Cert369

#print axioms Rank2Cert369.on_curve
#print axioms Rank2Cert369.indep
#print axioms Rank2Cert369.count
