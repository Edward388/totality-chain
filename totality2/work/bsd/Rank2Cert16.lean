/-
  bsd/Rank2Cert16.lean — T39 cycle 344 (goal G74): rank ≥ 2 for 8 of the 9 congruent curves in 3801–4000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert16
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (3841, (true, 641447, 11, 354078744), (true, 2599727297725441, 167551, 132439580637819892164000)),
   (3842, (true, 3690241, 30, 2476151711), (true, 6487202, 41, 1555199520)),
   (3865, (false, 2944656, 29, 2361931572), (true, 2297810317609, 10803, 3415373048399212252)),
   (3881, (true, 153649104361, 3160, 58280293402449141), (true, 26570917240586161, 705741, 4319739228536754365706760)),
   (3899, (true, 12682012, 57, 2133677854), (false, 20206207, 92, 117286256577)),
   (3930, (true, 515205, 11, 142307325), (true, 102966, 5, 9884736)),
   (3939, (true, 132613, 1, 48271132), (true, 47873293, 87, 259160811832)),
   (3985, (false, 451584, 73, 14267408736), (true, 247275625, 249, 156998714500))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 8 := rfl

end Rank2Cert16

#print axioms Rank2Cert16.on_curve
#print axioms Rank2Cert16.indep
#print axioms Rank2Cert16.count
