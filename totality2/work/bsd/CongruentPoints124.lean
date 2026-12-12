/-
  bsd/CongruentPoints124.lean — T39 goal G183: points for congruent curves in 23601–23800 with Tunnell A = 2B
  (n = 23606, 23619, 23639, 23645, 23655, 23686, 23694, 23701, 23705, 23709, 23717, 23718, 23730, 23737, 23746, 23766, 23779, 23790, 23795), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints124
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (23606, true, 481783808, 13, 10574586895488),
   (23619, true, 8313284170447369, 577524, 242125278730752144608155),
   (23639, true, 9516892, 19, 12996213846),
   (23645, true, 2338111733700625, 211922, 100723818545146262643375),
   (23655, true, 43669980, 37, 193609696950),
   (23686, true, 24986, 1, 1257360),
   (23694, true, 85623186, 41, 701355378240),
   (23701, true, 5556158676726025, 376494, 329868339142343347164835),
   (23705, true, 931225, 2, 893961525),
   (23709, false, 7056, 5, 49785372),
   (23717, true, 3615015625, 198, 210040365296125),
   (23718, true, 30150, 1, 3232080),
   (23730, false, 160286, 5, 228678688),
   (23737, true, 1374728029155625, 18377, 50970371330120319253800),
   (23746, true, 24304, 1, 807240),
   (23766, false, 25538, 3, 33937064),
   (23779, true, 268363, 1, 138475308),
   (23790, true, 9287616, 19, 10775956464),
   (23795, true, 6601005, 1, 16959469800)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 19 := rfl

end CongruentPoints124

#print axioms CongruentPoints124.on_curve
#print axioms CongruentPoints124.indep
#print axioms CongruentPoints124.count
