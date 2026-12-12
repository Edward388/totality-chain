/-
  bsd/Rank2Cert305.lean — T39 cycle 677 (goal G389): rank ≥ 2 for 5 of the 6 congruent curves in 61601–61800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert305
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (61690, (true, 607600, 3, 192392200), (false, 646551, 14, 9708462357)),
   (61745, (true, 347657640625, 2353, 37286477895315000), (true, 48681110524225, 25748, 183835596476560349025)),
   (61754, (false, 1517824, 5, 347771424), (true, 532350, 1, 385792680)),
   (61761, (false, 44100, 1, 9080190), (true, 963900, 1, 944397090)),
   (61770, (true, 92016, 1, 20688264), (true, 214959600, 1, 3151630175400))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 5 := rfl

end Rank2Cert305

#print axioms Rank2Cert305.on_curve
#print axioms Rank2Cert305.indep
#print axioms Rank2Cert305.count
