/-
  bsd/Rank2Cert151.lean — T39 cycle 506 (goal G222): rank ≥ 2 for 4 of the 11 congruent curves in 30801–31000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert151
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (30810, (false, 936975, 16, 7580702025), (true, 31600, 1, 1248200)),
   (30914, (true, 11654578, 19, 11468104752), (true, 1688634649, 46, 69338979322275)),
   (30970, (true, 1668422034, 31, 68138060117448), (false, 27253471230, 1493, 10470806707708200)),
   (30979, (true, 1028646603295441, 94686, 31765952293547202428815), (true, 204994933, 23, 2925650721708))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 4 := rfl

end Rank2Cert151

#print axioms Rank2Cert151.on_curve
#print axioms Rank2Cert151.indep
#print axioms Rank2Cert151.count
