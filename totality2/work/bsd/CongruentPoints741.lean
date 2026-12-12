/-
  bsd/CongruentPoints741.lean — T39 goal G845: points for congruent curves in 147001–147200 with Tunnell A = 2B
  (n = 147005, 147010, 147035, 147041, 147063, 147071, 147095, 147110, 147126, 147134, 147171), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints741
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (147005, true, 214245, 1, 72139500),
   (147010, true, 92341801, 6, 885896657099),
   (147035, true, 15494748977569, 8964, 39461459806542633103),
   (147041, true, 584030210558089, 33761, 13520455708269682012140),
   (147063, true, 65737161, 20, 237902785659),
   (147071, true, 3351136321, 101, 173467175276460),
   (147095, true, 10824678876308089, 77154, 1122527514161134796278213),
   (147110, true, 17642860, 7, 67638475500),
   (147126, true, 202914313, 34, 1576469416123),
   (147134, false, 948506, 3, 899938520),
   (147171, false, 63504, 1, 33456780)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 11 := rfl

end CongruentPoints741

#print axioms CongruentPoints741.on_curve
#print axioms CongruentPoints741.indep
#print axioms CongruentPoints741.count
