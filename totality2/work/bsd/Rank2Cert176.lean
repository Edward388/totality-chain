/-
  bsd/Rank2Cert176.lean — T39 cycle 535 (goal G249): rank ≥ 2 for 5 of the 7 congruent curves in 35801–36000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert176
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (35826, (false, 23696414, 395, 27210086648416), (true, 30559578, 29, 28237050072)),
   (35841, (false, 47104239, 89, 1921446628920), (true, 439698961, 86, 7356137720815)),
   (35931, (true, 38332, 1, 2614346), (true, 18967851, 11, 80409637980)),
   (35970, (false, 41504034, 41, 283280890464), (true, 329725, 3, 35940025)),
   (35985, (true, 712860, 1, 601107750), (true, 1093708098025, 5031, 633220517582982100))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 5 := rfl

end Rank2Cert176

#print axioms Rank2Cert176.on_curve
#print axioms Rank2Cert176.indep
#print axioms Rank2Cert176.count
