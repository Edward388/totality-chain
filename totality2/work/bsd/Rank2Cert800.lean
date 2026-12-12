/-
  bsd/Rank2Cert800.lean — T39 cycle 1922 (goal G857): rank ≥ 2 for 3 of the 7 congruent curves in 160601–160800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert800
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (160602, (true, 163125, 1, 11542725), (false, 8963316752, 301, 1085180799533480)),
   (160673, (true, 11645775, 7, 29284782120), (true, 13432225, 1, 49225582560)),
   (160746, (true, 195248213161, 454, 85022891575227125), (true, 640893937, 12, 16214210180279))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert800

#print axioms Rank2Cert800.on_curve
#print axioms Rank2Cert800.indep
#print axioms Rank2Cert800.count
