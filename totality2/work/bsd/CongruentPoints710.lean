/-
  bsd/CongruentPoints710.lean — T39 goal G842: points for congruent curves in 140801–141000 with Tunnell A = 2B
  (n = 140822, 140829, 140847, 140855, 140865, 140866, 140910, 140933, 140987, 140990, 140993, 140997, 140998), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints710
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (140822, true, 188397, 1, 54321135),
   (140829, true, 123116232525, 307, 42947150768095860),
   (140847, true, 404905473, 29, 7791175232820),
   (140855, true, 148720, 1, 18404100),
   (140865, true, 947711985025, 453, 922173084663723100),
   (140866, true, 14720497, 8, 44647267401),
   (140910, true, 708750, 1, 584766000),
   (140933, true, 14861327620632025, 303646, 879178559917726052351445),
   (140987, false, 13285811, 15, 104996494988),
   (140990, true, 4616331559225, 2378, 9769442203637150925),
   (140993, true, 511432371025, 1773, 182499365656651580),
   (140997, true, 271803, 1, 121146480),
   (140998, true, 1322893, 3, 429940225)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 13 := rfl

end CongruentPoints710

#print axioms CongruentPoints710.on_curve
#print axioms CongruentPoints710.indep
#print axioms CongruentPoints710.count
