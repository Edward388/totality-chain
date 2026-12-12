/-
  bsd/Rank2Cert76.lean — T39 cycle 424 (goal G139): rank ≥ 2 for 4 of the 7 congruent curves in 15801–16000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert76
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (15834, (true, 184093, 1, 78694343), (true, 3572829, 5, 6711757767)),
   (15841, (true, 3437497, 12, 4767808339), (true, 71791729, 41, 564899654880)),
   (15946, (true, 80802, 1, 22516824), (true, 96748, 1, 29681268)),
   (15977, (true, 2149679584465459225, 731619, 3151789187282876383184283740), (true, 1713260375152275625, 2728016, 2237106396701038318464741525))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 4 := rfl

end Rank2Cert76

#print axioms Rank2Cert76.on_curve
#print axioms Rank2Cert76.indep
#print axioms Rank2Cert76.count
