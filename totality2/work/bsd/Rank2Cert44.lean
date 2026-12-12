/-
  bsd/Rank2Cert44.lean — T39 cycle 384 (goal G105): rank ≥ 2 for 10 of the 14 congruent curves in 9401–9600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert44
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (9401, (true, 10201, 1, 399960), (true, 46788777, 8, 320019638421)),
   (9434, (true, 23973129, 50, 21035981883), (true, 27551020225, 1408, 3357958039173855)),
   (9435, (true, 116365, 1, 39564100), (true, 2609677225, 322, 123594300349325)),
   (9465, (false, 49195815, 158, 1620971815275), (true, 10060925865, 862, 721635228378675)),
   (9483, (true, 4134588, 17, 6294910230), (true, 24124295899201, 2910, 118489417370416412551)),
   (9490, (true, 346385, 2, 202635225), (false, 3869840, 33, 18851037400)),
   (9546, (true, 68413, 1, 17718967), (false, 2413995662, 2083, 2031558562767448)),
   (9554, (true, 1974025, 14, 877651515), (true, 2684674, 5, 4381387968)),
   (9579, (false, 96123, 7, 142438176), (true, 1315516, 11, 713667430)),
   (9595, (true, 1723969, 10, 1880584953), (true, 18705625, 22, 78368935125))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 10 := rfl

end Rank2Cert44

#print axioms Rank2Cert44.on_curve
#print axioms Rank2Cert44.indep
#print axioms Rank2Cert44.count
