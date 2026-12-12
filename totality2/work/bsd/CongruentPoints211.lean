/-
  bsd/CongruentPoints211.lean — T39 goal G278: points for congruent curves in 41001–41200 with Tunnell A = 2B
  (n = 41026, 41030, 41041, 41055, 41065, 41087, 41093, 41123, 41151, 41153, 41181, 41187, 41199), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints211
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (41026, true, 62658, 1, 11854752),
   (41030, true, 56774080, 27, 363601660400),
   (41041, true, 284089, 2, 123578715),
   (41055, true, 418761, 1, 269682084),
   (41065, true, 3178431, 1, 5666082996),
   (41087, true, 10948561117321, 14190, 23728595897949836381),
   (41093, true, 8613725, 7, 24580125660),
   (41123, true, 35033876267, 139, 6555722636681400),
   (41151, true, 243049, 1, 118093220),
   (41153, true, 311647, 1, 172454520),
   (41181, true, 613312, 1, 479226664),
   (41187, true, 2239395524521, 3640, 3250143633321506069),
   (41199, false, 1806849924, 301, 138836945759490)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 13 := rfl

end CongruentPoints211

#print axioms CongruentPoints211.on_curve
#print axioms CongruentPoints211.indep
#print axioms CongruentPoints211.count
