/-
  bsd/Rank2Cert1042.lean — T39 cycle 2440 (goal G890): rank ≥ 2 for 5 of the 12 congruent curves in 209001–209200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert1042
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (209001, (true, 44951292, 1, 301375937214), (true, 781387049521, 986, 666954034643120705)),
   (209009, (true, 4315023, 1, 8952917952), (true, 417224273041, 943, 241280002774881840)),
   (209066, (true, 22275253, 9, 68299107877), (true, 6014668, 1, 14741951268)),
   (209090, (false, 10115, 9, 1703339225), (true, 214774, 1, 22747368)),
   (209185, (true, 17906236, 9, 24504683966), (true, 1107827651562025, 34074, 35975964719743612815475))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 5 := rfl

end Rank2Cert1042

#print axioms Rank2Cert1042.on_curve
#print axioms Rank2Cert1042.indep
#print axioms Rank2Cert1042.count
