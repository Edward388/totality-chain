/-
  bsd/Rank2Cert1155.lean — T39 cycle 2666 (goal G901): rank ≥ 2 for 3 of the 7 congruent curves in 231601–231800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert1155
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (231602, (true, 1357225, 2, 1155541365), (false, 33127038, 13, 119987091840)),
   (231610, (false, 38455210, 13, 45273214800), (false, 7545150, 11, 74137339800)),
   (231785, (true, 374229025, 9, 7230344254100), (false, 4542868975, 191, 480686507136900))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert1155

#print axioms Rank2Cert1155.on_curve
#print axioms Rank2Cert1155.indep
#print axioms Rank2Cert1155.count
