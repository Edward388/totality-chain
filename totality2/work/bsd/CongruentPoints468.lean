/-
  bsd/CongruentPoints468.lean — T39 goal G710: points for congruent curves in 92401–92600 with Tunnell A = 2B
  (n = 92410, 92411, 92415, 92418, 92449, 92514, 92519, 92534, 92535, 92537, 92549, 92559, 92591), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints468
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (92410, false, 48532090, 23, 40840976400),
   (92411, true, 95139, 1, 6976860),
   (92415, true, 11591752225, 273, 1003826565395200),
   (92418, true, 6880177, 8, 9218876905),
   (92449, true, 129982801, 7, 1481033679840),
   (92514, false, 578, 1, 2224144),
   (92519, false, 86247, 1, 9833712),
   (92534, true, 561834, 1, 415374960),
   (92535, true, 20238784, 11, 75846571352),
   (92537, true, 93025, 1, 2902380),
   (92549, false, 24562611, 17, 52464613740),
   (92559, true, 98590336149342361, 104286, 30954862728937776105546805),
   (92591, true, 13020863881, 375, 9289699956404)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 13 := rfl

end CongruentPoints468

#print axioms CongruentPoints468.on_curve
#print axioms CongruentPoints468.indep
#print axioms CongruentPoints468.count
