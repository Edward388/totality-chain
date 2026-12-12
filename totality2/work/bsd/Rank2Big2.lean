/-
  bsd/Rank2Big2.lean — T39 goal G854c (route j, large points): rank >= 2 for 5 congruent curves E_n
  (n = 119321, 170722, 179593, 192707, 195554), root number +1, missing from earlier Rank2/3/4Cert and Rank2Heeg files, from two points each
  whose 2-descent images are independent of each other and of the torsion images. The images exceed the 2^256 fuel of
  DescentCert.isSqN, so independence uses HeegnerBigDefs.nontrivC (certified non-squares, SqTest.nsq). Points were
  found by PARI/GP ellrank on the curves Y^2 = X^3 - 6snX^2 + n^2X 2-isogenous through (±n, 0) (a2_r2j 32005828, search only); every check below
  is by rfl in Lean 4 core.
-/
import bsd.HeegnerBigDefs

namespace Rank2Big2
open CongruentPoints5 DescentCert Rank2Cert HeegnerBigDefs

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (119321, (true, 3613959853107651961, 5283679, 2664425954696710410970034040), (true, 39918274744139080302779874885479057610761582614124976161, 14489221549955513738802260, 196366463067247809030683466279680793986256845745809838480868206790648617788525136591)),
   (170722, (false, 1559903762087462674962433600, 149789403769, 138173564520791337232991317383466936998480), (true, 5928150413681284700811392317491465331401295061566881, 179158887587975819348840, 174125919382243547037317911023351416973202836804425630993523075151265706548721)),
   (179593, (true, 9847427331832057758025, 112344239, 950961788998656097088186734394280), (false, 87690078970607494494672891715235965733124529628736, 27639148904752865020405, 988053593619802396809803310142363365229628755844911650229496025467752880088)),
   (192707, (false, 1752157017854343589136400, 3016657937, 96630198396716497931716145557471860), (true, 403550437002542255138134340331720581222412136129, 1435429959697669768980, 45775559836148106454136803356672945248496935084649658074244456920051617)),
   (195554, (true, 5170600177471446553273, 49850658, 370155948164517093789405178145267), (true, 201962247608485076782947511062798979688295328694018, 31723991624295075980713, 644297552763697723875678933652649516685089957219386402596839889204168585792))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl

/-- independence of the two images and of their product from the torsion images, with certified non-squares -/
def indepRowC (r : Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) : Bool :=
  let a := img r.1 r.2.1; let b := img r.1 r.2.2
  nontrivC r.1 a && nontrivC r.1 b && nontrivC r.1 (a.1 * b.1, a.2 * b.2)

set_option maxRecDepth 100000 in
theorem indep : rows.all indepRowC = true := rfl
theorem count : rows.length = 5 := rfl

end Rank2Big2

#print axioms Rank2Big2.on_curve
#print axioms Rank2Big2.indep
#print axioms Rank2Big2.count
