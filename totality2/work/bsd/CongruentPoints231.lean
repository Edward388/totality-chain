/-
  bsd/CongruentPoints231.lean — T39 goal G301: points for congruent curves in 45001–45200 with Tunnell A = 2B
  (n = 45005, 45015, 45029, 45030, 45037, 45038, 45041, 45065, 45066, 45069, 45079, 45087, 45095, 45105, 45115, 45118, 45127, 45149, 45182, 45195), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints231
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (45005, true, 461605225, 82, 7489129255725),
   (45015, true, 101554020060, 1499, 2888355558014550),
   (45029, true, 19077790402969, 17810, 55241583216909751797),
   (45030, true, 187230, 1, 78636600),
   (45037, false, 171396, 5, 460700442),
   (45038, true, 59150, 1, 9325680),
   (45041, false, 23409, 1, 5887440),
   (45065, false, 30625, 1, 5785500),
   (45066, true, 94192, 1, 25384744),
   (45069, false, 559591727, 698, 519258161668337),
   (45079, true, 97327478589961, 46453, 31488858305919067380),
   (45087, true, 8187537, 7, 22558716720),
   (45095, true, 2723968698025, 1718, 4490390474091845325),
   (45105, true, 235225, 1, 111967100),
   (45115, true, 1661521, 4, 1929025881),
   (45118, true, 46818, 1, 2705040),
   (45127, true, 6000368689225, 11431, 2721127532298129240),
   (45149, false, 2311247, 12, 9238375063),
   (45182, true, 413362, 3, 47740400),
   (45195, false, 136207725, 59, 918829198800)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 20 := rfl

end CongruentPoints231

#print axioms CongruentPoints231.on_curve
#print axioms CongruentPoints231.indep
#print axioms CongruentPoints231.count
