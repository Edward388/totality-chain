/-
  bsd/CongruentPoints181.lean — T39 goal G245: points for congruent curves in 35001–35200 with Tunnell A = 2B
  (n = 35013, 35061, 35070, 35085, 35089, 35122, 35123, 35129, 35139, 35147), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints181
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (35013, true, 13334211, 5, 48586231584),
   (35061, false, 64815725, 43, 10068418360),
   (35070, true, 35574, 1, 1125432),
   (35085, true, 245760, 1, 120585600),
   (35089, false, 1620529, 17, 12743239200),
   (35122, true, 31953897, 26, 120888397995),
   (35123, true, 32887900, 9, 187898439070),
   (35129, false, 68121, 257, 605581418520),
   (35139, true, 36517, 1, 1898884),
   (35147, true, 30117628130209, 21230, 140573860633521975927)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints181

#print axioms CongruentPoints181.on_curve
#print axioms CongruentPoints181.indep
#print axioms CongruentPoints181.count
