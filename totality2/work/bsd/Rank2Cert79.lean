/-
  bsd/Rank2Cert79.lean — T39 cycle 427 (goal G142): rank ≥ 2 for 7 of the 10 congruent curves in 16401–16600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert79
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (16419, (true, 24843, 1, 2938572), (true, 6255806347921, 18904, 5426651850148289735)),
   (16465, (true, 297025, 3, 140293900), (false, 2025, 1, 735300)),
   (16482, (true, 181138, 3, 44243920), (false, 5230200498, 1933, 4437730494639360)),
   (16505, (true, 218005225, 22, 3216685403475), (true, 1183657146553207225, 4357088, 1241831851480131533428039725)),
   (16530, (true, 37845, 1, 6622875), (true, 18150, 1, 1009800)),
   (16531, (true, 3183780625, 438, 15844409542225), (true, 428695861, 113, 7725578079780)),
   (16539, (true, 821437, 7, 121572676), (true, 699645937340319989881, 5283586, 18506205498603555024639842963845))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 7 := rfl

end Rank2Cert79

#print axioms Rank2Cert79.on_curve
#print axioms Rank2Cert79.indep
#print axioms Rank2Cert79.count
