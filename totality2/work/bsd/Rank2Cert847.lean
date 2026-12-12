/-
  bsd/Rank2Cert847.lean — T39 cycle 2034 (goal G871): rank ≥ 2 for 5 of the 8 congruent curves in 170001–170200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert847
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (170027, (true, 3553225, 4, 4308640635), (false, 7970384708, 4911, 366097347292246570)),
   (170051, (true, 10882036489, 90, 1126050924601763), (true, 2986911900, 107, 123799635105090)),
   (170065, (true, 134521415, 19, 1388261002800), (true, 10365886969, 3, 1055382038469928)),
   (170138, (true, 102774742225, 534, 29045881797990535), (true, 3407544913, 132, 98082414601255)),
   (170185, (true, 31889840057881, 8903, 163180620848820598296), (true, 74685287464225, 20491, 187698672965051896200))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 5 := rfl

end Rank2Cert847

#print axioms Rank2Cert847.on_curve
#print axioms Rank2Cert847.indep
#print axioms Rank2Cert847.count
