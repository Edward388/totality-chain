/-
  bsd/CongruentPoints85.lean — T39 goal G139: points for congruent curves in 15801–16000 with Tunnell A = 2B
  (n = 15805, 15806, 15811, 15829, 15833, 15834, 15839, 15841, 15845, 15855, 15857, 15878, 15879, 15910, 15918, 15934, 15941, 15946, 15949, 15951, 15973, 15977, 15983, 15990, 15997), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints85
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (15805, true, 40612670245, 513, 8141466191212900),
   (15806, true, 17844974, 11, 74948890800),
   (15811, true, 619415713, 72, 15280494666353),
   (15829, true, 22777931, 19, 105234041220),
   (15833, false, 31587119, 60, 266657653529),
   (15834, true, 184093, 1, 78694343),
   (15839, true, 2839225, 11, 3529724520),
   (15841, true, 3437497, 12, 4767808339),
   (15845, true, 502587162557660041, 787152, 356233050730528119043402789),
   (15855, true, 37905, 1, 6703200),
   (15857, true, 1062352797025, 6572, 837050045496956655),
   (15878, true, 436178, 1, 287877480),
   (15879, false, 6399, 38, 1834198695),
   (15910, true, 492389907025, 2938, 331801539118011975),
   (15918, true, 1867502413, 279, 60380927168975),
   (15934, true, 25538, 1, 3189312),
   (15941, true, 5078491, 1, 11444580840),
   (15946, true, 80802, 1, 22516824),
   (15949, true, 714527018209, 6570, 161722283923348073),
   (15951, false, 15876, 1, 194670),
   (15973, true, 1077952680025, 5874, 961841537780503445),
   (15977, true, 2149679584465459225, 731619, 3151789187282876383184283740),
   (15983, true, 24141378503, 553, 3673282616417700),
   (15990, true, 16810, 1, 672400),
   (15997, true, 1848906465025, 9306, 1664904968517450905)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 25 := rfl

end CongruentPoints85

#print axioms CongruentPoints85.on_curve
#print axioms CongruentPoints85.indep
#print axioms CongruentPoints85.count
