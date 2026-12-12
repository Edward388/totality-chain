/-
  bsd/Rank2Heeg21.lean — T39 cycle 1888 (goal G854b): rank >= 2 for 1 congruent curves E_n (n from 149834 to 149834,
  root number +1, missing from earlier Rank2/3/4Cert files) from two points each whose 2-descent images are
  independent of each other and of the torsion images (as Rank2Cert). Points were found by PARI/GP ellrank (effort 8, known point as hint) on Kamiak
  (search only); every check below is by rfl in Lean 4 core. All tested integers are below 2^256 (isqrtGo fuel).
-/
import bsd.Rank2Cert

namespace Rank2Heeg21
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (149834, (true, 714540787682, 2111, 215069997869807736), (true, 296782949827141099831889674902, 97200171287, 161678950047527482555095345727916848665150624))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 1 := rfl

end Rank2Heeg21

#print axioms Rank2Heeg21.on_curve
#print axioms Rank2Heeg21.indep
#print axioms Rank2Heeg21.count
