/-
  bsd/Rank2Cert415.lean — T39 cycle 978 (goal G642): rank ≥ 2 for 3 of the 6 congruent curves in 83601–83800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert415
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (83681, (false, 82369, 1, 4236120), (true, 1251823084801, 1023, 1397169481908834440)),
   (83762, (true, 114688, 1, 26530560), (false, 764119, 10, 7291432779)),
   (83793, (false, 69632, 1, 12299840), (true, 8739006104761, 2990, 25738992845187926491))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert415

#print axioms Rank2Cert415.on_curve
#print axioms Rank2Cert415.indep
#print axioms Rank2Cert415.count
