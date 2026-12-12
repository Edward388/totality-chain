/-
  bsd/Rank2Cert117.lean — T39 cycle 468 (goal G185): rank ≥ 2 for 2 of the 2 congruent curves in 24001–24200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert117
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (24081, (true, 60809148, 11, 473646380562), (false, 158447, 24, 5520910087)),
   (24161, (true, 224090271426025, 18031, 3352490227184911215060), (true, 158060439139681, 80475, 281007379810805352796))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert117

#print axioms Rank2Cert117.on_curve
#print axioms Rank2Cert117.indep
#print axioms Rank2Cert117.count
