/-
  bsd/CongruentPoints598.lean — T39 goal G806: points for congruent curves in 118401–118600 with Tunnell A = 2B
  (n = 118427, 118437, 118470, 118473, 118489, 118495, 118545, 118594), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints598
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (118427, false, 106875, 1, 16678200),
   (118437, false, 108900, 1, 15365790),
   (118470, true, 439230, 1, 280308600),
   (118473, true, 255025, 1, 114047180),
   (118489, true, 7195959241, 137, 580542859856520),
   (118495, true, 540888049, 19, 12540031974132),
   (118545, true, 471345, 1, 313198200),
   (118594, false, 86247, 2, 136992093)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 8 := rfl

end CongruentPoints598

#print axioms CongruentPoints598.on_curve
#print axioms CongruentPoints598.indep
#print axioms CongruentPoints598.count
