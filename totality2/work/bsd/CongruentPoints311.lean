/-
  bsd/CongruentPoints311.lean — T39 goal G386: points for congruent curves in 61001–61200 with Tunnell A = 2B
  (n = 61003, 61030, 61046, 61061, 61094, 61098, 61139, 61161, 61165, 61171, 61174, 61186, 61189, 61198), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints311
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (61003, true, 83628707432101225, 534218, 23654425804947308427970515),
   (61030, true, 153102170, 49, 548960817600),
   (61046, true, 797004, 1, 709435740),
   (61061, true, 92229037901, 1075, 18035774537805024),
   (61094, false, 684258354, 1171, 2191330672563240),
   (61098, true, 497868325581, 2765, 121565778454852479),
   (61139, true, 8273903521, 306, 543365519653385),
   (61161, true, 69375, 1, 8624700),
   (61165, true, 83057431552225, 19482, 726781823058009624425),
   (61171, true, 90387, 1, 20005656),
   (61174, true, 3160098, 1, 5616547512),
   (61186, false, 55778, 1, 5939856),
   (61189, false, 44125267, 31, 258186912228),
   (61198, true, 25305373, 7, 126400338135)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 14 := rfl

end CongruentPoints311

#print axioms CongruentPoints311.on_curve
#print axioms CongruentPoints311.indep
#print axioms CongruentPoints311.count
