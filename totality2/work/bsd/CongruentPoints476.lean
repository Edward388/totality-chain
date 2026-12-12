/-
  bsd/CongruentPoints476.lean — T39 goal G721: points for congruent curves in 94001–94200 with Tunnell A = 2B
  (n = 94019, 94047, 94053, 94054, 94061, 94067, 94070, 94078, 94081, 94083, 94089, 94106, 94166, 94170, 94177, 94181), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints476
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (94019, true, 6759981, 7, 12862371360),
   (94047, false, 234623, 4, 719955775),
   (94053, true, 162747, 1, 53581320),
   (94054, true, 94302, 1, 2098824),
   (94061, false, 693668, 3, 404150894),
   (94067, true, 24593125, 7, 119799687300),
   (94070, true, 18129264470, 209, 2377487435353200),
   (94078, true, 49710062576, 725, 1132761861370824),
   (94081, false, 54756, 1, 17902170),
   (94083, false, 742682688, 133, 40587471916200),
   (94089, true, 182521600, 43, 745918827920),
   (94106, false, 712121287, 94, 11456480143437),
   (94166, false, 292775, 18, 16507683395),
   (94170, true, 222066, 1, 94770936),
   (94177, true, 186477186592225, 36576, 1877352186649717776815),
   (94181, false, 775973, 3, 300461876)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 16 := rfl

end CongruentPoints476

#print axioms CongruentPoints476.on_curve
#print axioms CongruentPoints476.indep
#print axioms CongruentPoints476.count
