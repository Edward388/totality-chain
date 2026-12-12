/-
  bsd/Rank2Big3.lean — T39 goal G854c (route k, large points): rank >= 2 for 2 congruent curves E_n
  (n = 128866, 150913), root number +1, missing from earlier Rank2/3/4Cert and Rank2Heeg files, from two points each
  whose 2-descent images are independent of each other and of the torsion images. The images exceed the 2^256 fuel of
  DescentCert.isSqN, so independence uses HeegnerBigDefs.nontrivC (certified non-squares, SqTest.nsq). Points were
  found by PARI/GP ellrank at effort 4 on the three curves 2-isogenous to E_n (a2_r2k 32005852, search only); every check below
  is by rfl in Lean 4 core.
-/
import bsd.HeegnerBigDefs

namespace Rank2Big3
open CongruentPoints5 DescentCert Rank2Cert HeegnerBigDefs

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (128866, (true, 17003737439105194641699153, 11482816336, 2644893208291260019217575731735967833), (true, 25210075234523081794828577661465847225562817530238168258, 11972140128982259760659641, 86147704197504292100837940131676191488046038423305655129572114930878789281533644928)),
   (150913, (true, 410825926551853922094832, 1323162033, 201641768399853275912247067660589860), (true, 196560341752634058969323593881493866547263295753087, 18454692314212253389201, 2659896453519974686018851886127642321114178681050347168551976116565979582040))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl

/-- independence of the two images and of their product from the torsion images, with certified non-squares -/
def indepRowC (r : Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) : Bool :=
  let a := img r.1 r.2.1; let b := img r.1 r.2.2
  nontrivC r.1 a && nontrivC r.1 b && nontrivC r.1 (a.1 * b.1, a.2 * b.2)

set_option maxRecDepth 100000 in
theorem indep : rows.all indepRowC = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Big3

#print axioms Rank2Big3.on_curve
#print axioms Rank2Big3.indep
#print axioms Rank2Big3.count
