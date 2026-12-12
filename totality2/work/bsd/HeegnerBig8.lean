/-
  bsd/HeegnerBig8.lean — T39 goal G853 (G853b): half points for the three large Heegner points with trivial 2-descent
  image (n = 6005, 14005, 15005; the PARI ellheegner point P is 2Q, Q found by ellisdivisible in tools/pari_half.gp,
  a2_half 31996820; for 15005 Q is again divisible and the generator of ellsaturation (tools/pari_sat.gp, a2_half
  31996893) is used — PARI is a search tool only). Lean 4 core, rfl, with HeegnerBigDefs.nontrivC:
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) of Q differs from every torsion image
  n: 6005, 14005, 15005.
-/
import bsd.HeegnerBigDefs

namespace HeegnerBig8
open CongruentPoints5 Rank2Cert HeegnerBigDefs

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (6005, false, 4441386877979442405604, 1269277703, 572783688595681480848735261720894),
   (14005, false, 270498266172636407555811822405, 5877224413723, 208590925828167449381430955134058162164080100),
   (15005, false, 653967848644, 6805, 189903164622815754)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontrivC n (img n (s, a, b, c))) = true := rfl
theorem count : pts.length = 3 := rfl

end HeegnerBig8

#print axioms HeegnerBig8.on_curve
#print axioms HeegnerBig8.indep
#print axioms HeegnerBig8.count
