/-
  bsd/Rank2Cert937.lean — T39 cycle 2228 (goal G880): rank ≥ 2 for 3 of the 7 congruent curves in 188001–188200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert937
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (188105, (true, 86595401092225, 14309, 721740165070769838600), (true, 14422159535831904025, 2850548, 54461884482608229035320691325)),
   (188123, (true, 108807101, 5, 1133913121224), (true, 87514797241, 130, 25872325434703461)),
   (188194, (false, 173056, 1, 30763200), (true, 12739110117721, 1746, 45422158952513724355))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert937

#print axioms Rank2Cert937.on_curve
#print axioms Rank2Cert937.indep
#print axioms Rank2Cert937.count
