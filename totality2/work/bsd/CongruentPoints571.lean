/-
  bsd/CongruentPoints571.lean — T39 goal G784: points for congruent curves in 113001–113200 with Tunnell A = 2B
  (n = 113029, 113033, 113035, 113082, 113102, 113105, 113106, 113113, 113162, 113165, 113199), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints571
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (113029, true, 461563, 1, 304030992),
   (113033, false, 26896, 5, 463414308),
   (113035, true, 7207785, 2, 19312859475),
   (113082, true, 2894418, 1, 4920510600),
   (113102, true, 25328737, 12, 97626419695),
   (113105, true, 15367321225, 358, 632353450205475),
   (113106, false, 14253134, 15, 79595263664),
   (113113, true, 1880433, 4, 700060425),
   (113162, true, 72807417, 22, 409315008915),
   (113165, false, 3364, 5, 164089134),
   (113199, false, 2055004143, 623, 1989525274985016)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 11 := rfl

end CongruentPoints571

#print axioms CongruentPoints571.on_curve
#print axioms CongruentPoints571.indep
#print axioms CongruentPoints571.count
