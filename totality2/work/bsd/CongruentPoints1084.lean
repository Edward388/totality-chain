/-
  bsd/CongruentPoints1084.lean — T39 goal G893: points for congruent curves in 215601–215800 with Tunnell A = 2B
  (n = 215606, 215623, 215665, 215670, 215689, 215695, 215710, 215715, 215717, 215735, 215742, 215754, 215763, 215795, 215798), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1084
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (215606, false, 257785046, 47, 6429965670960),
   (215623, true, 2961369332956225, 109504, 78569683348050021490785),
   (215665, true, 1167347389017159289, 316593, 1261030824027319340983303612),
   (215670, true, 39198705, 8, 229700241225),
   (215689, true, 13444784224369, 6077, 39714911920407307320),
   (215695, true, 931225, 2, 338150475),
   (215710, true, 3845521, 2, 7348790631),
   (215715, true, 648643179, 43, 13027592329992),
   (215717, false, 55401587, 31, 1486887728340),
   (215735, true, 110029715145025, 2212, 1154104133443293474975),
   (215742, false, 5305850, 283, 39800179893320),
   (215754, true, 216832, 1, 10055584),
   (215763, true, 40743099, 5, 257775262632),
   (215795, true, 361152206040025, 40282, 1680607861656741804075),
   (215798, true, 249030892, 23, 3492658260300)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 15 := rfl

end CongruentPoints1084

#print axioms CongruentPoints1084.on_curve
#print axioms CongruentPoints1084.indep
#print axioms CongruentPoints1084.count
