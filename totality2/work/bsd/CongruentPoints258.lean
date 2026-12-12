/-
  bsd/CongruentPoints258.lean — T39 goal G330: points for congruent curves in 50401–50600 with Tunnell A = 2B
  (n = 50406, 50422, 50447, 50466, 50479, 50486, 50502, 50523, 50530, 50534, 50537, 50542, 50546, 50583, 50585), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints258
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (50406, false, 1253094, 7, 2382578640),
   (50422, true, 152482229062, 1227, 51639563300727680),
   (50447, true, 3379445689, 30, 196439585673637),
   (50466, true, 2334462, 1, 3565978416),
   (50479, true, 7011125509609, 9177, 14762373861346281820),
   (50486, false, 7992002, 171, 4173348106088),
   (50502, true, 57798, 1, 6757920),
   (50523, true, 1264131, 5, 58082904),
   (50530, false, 18427671, 98, 2081724924117),
   (50534, true, 69938, 1, 12786312),
   (50537, true, 1570021530025, 4833, 1297047562178423120),
   (50542, true, 17260093, 11, 67055461305),
   (50546, true, 53138, 1, 3778992),
   (50583, false, 1192464, 5, 459652284),
   (50585, true, 456775, 3, 25081100)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 15 := rfl

end CongruentPoints258

#print axioms CongruentPoints258.on_curve
#print axioms CongruentPoints258.indep
#print axioms CongruentPoints258.count
