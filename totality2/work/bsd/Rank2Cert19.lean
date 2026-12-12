/-
  bsd/Rank2Cert19.lean — T39 cycle 347 (goal G77): rank ≥ 2 for 7 of the 9 congruent curves in 4401–4600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert19
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (4402, (true, 5202, 1, 199920), (false, 33982479, 280, 2002064053431)),
   (4441, (true, 234322796761, 3720, 109457722573419491), (true, 253304940022339921, 4034491, 122185489339884393455384280)),
   (4466, (true, 11397232, 47, 19267020696), (true, 18502, 1, 2442264)),
   (4490, (false, 78400, 37, 1720966800), (false, 123210, 7, 63980400)),
   (4529, (true, 9583, 1, 826728), (true, 10297681, 17, 32777239440)),
   (4587, (true, 57963, 1, 13911120), (false, 132831875, 3763, 748595858496200)),
   (4595, (false, 3286234639, 1012, 193099514069559), (true, 6193696995, 677, 458400262567500))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 7 := rfl

end Rank2Cert19

#print axioms Rank2Cert19.on_curve
#print axioms Rank2Cert19.indep
#print axioms Rank2Cert19.count
