/-
  bsd/Rank2Cert160.lean — T39 cycle 515 (goal G231): rank ≥ 2 for 4 of the 7 congruent curves in 32601–32800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert160
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (32610, (false, 33819210, 247, 11568143802600), (true, 1653360, 7, 546057000)),
   (32745, (false, 2537649, 13, 7834004424), (true, 1545564, 5, 1629797238)),
   (32754, (true, 1124554, 1, 1192027240), (false, 52535150, 161, 6141975308720)),
   (32770, (true, 1851505, 4, 2416214025), (true, 12126693005200225, 246228, 1317362243798839768785775))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 4 := rfl

end Rank2Cert160

#print axioms Rank2Cert160.on_curve
#print axioms Rank2Cert160.indep
#print axioms Rank2Cert160.count
