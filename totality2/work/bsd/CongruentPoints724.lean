/-
  bsd/CongruentPoints724.lean — T39 goal G843: points for congruent curves in 143601–143800 with Tunnell A = 2B
  (n = 143623, 143630, 143661, 143663, 143671, 143691, 143695, 143715, 143723, 143737, 143773, 143781, 143785, 143786, 143787), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints724
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (143623, true, 11904998497, 256, 795338526834705),
   (143630, true, 304495600, 43, 2599326689400),
   (143661, false, 16373469, 23, 300292017480),
   (143663, true, 1587624025, 6, 63258543621845),
   (143671, true, 5838433201225, 806, 14105515848804001155),
   (143691, true, 165483, 1, 33390792),
   (143695, true, 16518675625, 22, 2123043967357875),
   (143715, true, 59530185, 8, 453794494725),
   (143723, true, 511483862761, 370, 365532786856970259),
   (143737, true, 283018153, 41, 2479239020280),
   (143773, false, 137275, 1, 15833460),
   (143781, false, 4356, 1, 9485190),
   (143785, false, 37249, 5, 693725376),
   (143786, true, 209083833, 38, 356274618483),
   (143787, true, 20790525, 1, 94795516620)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 15 := rfl

end CongruentPoints724

#print axioms CongruentPoints724.on_curve
#print axioms CongruentPoints724.indep
#print axioms CongruentPoints724.count
