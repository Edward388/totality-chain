/-
  bsd/Rank2Cert230.lean — T39 cycle 595 (goal G309): rank ≥ 2 for 3 of the 9 congruent curves in 46601–46800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert230
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (46690, (true, 117740, 1, 37088100), (false, 2158435, 7, 1114272375)),
   (46754, (false, 1354896, 25, 33976952808), (true, 116162, 1, 36242544)),
   (46793, (true, 29994313, 4, 164218863675), (true, 23646584133744274609, 21984195, 33588340974861692386222018648))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert230

#print axioms Rank2Cert230.on_curve
#print axioms Rank2Cert230.indep
#print axioms Rank2Cert230.count
