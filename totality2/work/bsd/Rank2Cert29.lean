/-
  bsd/Rank2Cert29.lean — T39 cycle 367 (goal G90): rank ≥ 2 for 8 of the 9 congruent curves in 6401–6600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert29
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (6402, (true, 235225, 4, 102699235), (true, 41250, 1, 8276400)),
   (6409, (true, 243049, 6, 37672595), (true, 900601, 6, 826147205)),
   (6411, (false, 507, 7, 7073352), (true, 3931505314748089, 627724, 188889164039004662736685)),
   (6441, (true, 319225, 7, 27070280), (true, 15472137, 49, 1868772816)),
   (6531, (true, 5475603, 11, 12678772932), (true, 141148, 3, 48211982)),
   (6545, (true, 7225, 1, 260100), (true, 10780, 1, 889350)),
   (6555, (false, 1734605, 567, 2775485505500), (true, 10051, 1, 763876)),
   (6594, (true, 99372, 1, 31256316), (true, 27951966, 65, 12000710736))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 8 := rfl

end Rank2Cert29

#print axioms Rank2Cert29.on_curve
#print axioms Rank2Cert29.indep
#print axioms Rank2Cert29.count
