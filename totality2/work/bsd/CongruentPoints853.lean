/-
  bsd/CongruentPoints853.lean — T39 goal G870: points for congruent curves in 169401–169600 with Tunnell A = 2B
  (n = 169405, 169419, 169429, 169435, 169455, 169505, 169510, 169545, 169547, 169554, 169565, 169566, 169570), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints853
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (169405, true, 80612833756225, 18894, 478581171763224396025),
   (169419, true, 538974754201, 1764, 82324869638502205),
   (169429, true, 10928129257762249, 105630, 1125178459449716313666557),
   (169435, false, 12635, 1, 18992400),
   (169455, true, 1615471, 1, 2041955344),
   (169505, false, 19529905, 11, 27685635900),
   (169510, true, 493790, 1, 325901400),
   (169545, true, 146954993745, 593, 51490216985489100),
   (169547, true, 1105923824017489, 50170, 33929472689618657602737),
   (169554, false, 996611, 3, 1153635175),
   (169565, false, 508475, 3, 1026031600),
   (169566, true, 27074038, 9, 121399986392),
   (169570, true, 179180, 1, 24505500)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 13 := rfl

end CongruentPoints853

#print axioms CongruentPoints853.on_curve
#print axioms CongruentPoints853.indep
#print axioms CongruentPoints853.count
