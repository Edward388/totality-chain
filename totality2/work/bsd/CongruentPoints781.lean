/-
  bsd/CongruentPoints781.lean — T39 goal G851: points for congruent curves in 155001–155200 with Tunnell A = 2B
  (n = 155006, 155015, 155057, 155062, 155129, 155130, 155141, 155166, 155170, 155181, 155185), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints781
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (155006, true, 225694, 1, 77933520),
   (155015, true, 168560, 1, 27180300),
   (155057, true, 245392225, 7, 3842226233040),
   (155062, true, 128884689, 20, 1282617754137),
   (155129, true, 2234132704491769, 119894, 6487344343222368627195),
   (155130, false, 1530150, 121, 2809528473600),
   (155141, true, 1181503129, 66, 33312595184245),
   (155166, true, 158466, 1, 12806640),
   (155170, true, 16946405, 1, 69758665725),
   (155181, true, 389077, 1, 222552044),
   (155185, true, 9124483648009800625, 1207284, 27553639260498093712963723625)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 11 := rfl

end CongruentPoints781

#print axioms CongruentPoints781.on_curve
#print axioms CongruentPoints781.indep
#print axioms CongruentPoints781.count
