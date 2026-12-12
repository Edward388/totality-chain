/-
  bsd/Rank2CertMiss2.lean — T39 cycle 827 (goal G398): rank ≥ 2 for 12 of the remaining 114 finished n (of the 272 congruent
  curves in 50001–63200 with Tunnell A = 2B, root number +1 and only one point in box 6000) from two points of the
  quartic search in box 30000 (Kamiak a2_miss 31945733) whose 2-descent images are independent of each other and of
  the torsion images (as Rank2Cert). Lean 4 core, rfl.
-/
import bsd.Rank2Cert

namespace Rank2CertMiss2
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (50530, (false, 18427671, 98, 2081724924117), (true, 115740092780, 1453, 15272468949008700)),
   (51186, (true, 11491257, 14, 18995047821), (true, 2381802538137, 6608, 1270249590113016381)),
   (55729, (true, 135031367, 13, 1565283606264), (true, 54955066090650961, 731153, 10825519918664632677909840)),
   (56602, (true, 91499317, 27, 781188093595), (true, 5327322686, 55, 388632466112184)),
   (57043, (true, 22819729, 20, 1622885433), (false, 270209583, 88, 5744432408295)),
   (57507, (true, 303579888, 71, 1570336039980), (true, 1359659358536351041, 4813810, 314747059336622960231211911)),
   (57921, (true, 2637921, 1, 4283393400), (true, 190588023844156103881, 32762819, 2487202591368889049319402709600)),
   (58611, (false, 27018003, 31, 256890809736), (true, 3259270588, 227, 69954283349398)),
   (59754, (true, 62658, 1, 4719528), (true, 11739126016222, 13483, 15248733579133692616)),
   (60177, (false, 711726539247, 27842, 39349336703861934225), (true, 593915665048225, 94062, 6413569065085352843465)),
   (60490, (true, 546526, 3, 35519176), (false, 5331685315, 749, 2447101074621225)),
   (63089, (false, 12440425127, 606, 2180014141307093), (true, 25212893070209, 10285, 122084674373091014052))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 12 := rfl

end Rank2CertMiss2

#print axioms Rank2CertMiss2.on_curve
#print axioms Rank2CertMiss2.indep
#print axioms Rank2CertMiss2.count
