/-
  bsd/CongruentPoints981.lean — T39 goal G883: points for congruent curves in 195001–195200 with Tunnell A = 2B
  (n = 195054, 195058, 195063, 195065, 195119, 195123, 195130, 195135, 195143, 195146, 195149, 195153, 195177), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints981
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (195054, true, 201898, 1, 23420168),
   (195058, false, 1387778, 3, 1266559840),
   (195063, false, 49228487, 18, 278083580005),
   (195065, true, 133228650025, 477, 45851409493595900),
   (195119, true, 193889628241, 769, 68611273984342320),
   (195123, true, 5791324071289, 3400, 12836372603681034163),
   (195130, false, 44793711, 20, 427797726663),
   (195135, true, 28958874009025, 10107, 113043989162518777900),
   (195143, true, 3128697, 2, 5359078725),
   (195146, true, 819240716, 23, 23261711641980),
   (195149, false, 13851, 7, 1125388620),
   (195153, true, 12274238978521, 7505, 19135739513410725556),
   (195177, true, 198025, 1, 14891480)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 13 := rfl

end CongruentPoints981

#print axioms CongruentPoints981.on_curve
#print axioms CongruentPoints981.indep
#print axioms CongruentPoints981.count
