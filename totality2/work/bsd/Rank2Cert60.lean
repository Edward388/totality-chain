/-
  bsd/Rank2Cert60.lean — T39 cycle 403 (goal G121): rank ≥ 2 for 5 of the 7 congruent curves in 12601–12800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert60
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (12673, (true, 13248, 1, 444360), (true, 13957135605625, 31017, 25380652138292478700)),
   (12682, (true, 2339897, 2, 3578434125), (true, 63834086667187225, 101764, 16127908623991279703843715)),
   (12747, (true, 638428, 1, 510013070), (false, 46434549, 125, 1319815025676)),
   (12761, (true, 43687, 1, 8732976), (true, 77338463704441, 44609, 642423513665430413400)),
   (12785, (true, 22242844385, 1238, 1569774577202775), (true, 3067909887025, 2992, 5369841567570309975))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 5 := rfl

end Rank2Cert60

#print axioms Rank2Cert60.on_curve
#print axioms Rank2Cert60.indep
#print axioms Rank2Cert60.count
