/-
  bsd/CongruentPoints269.lean — T39 goal G341: points for congruent curves in 52601–52800 with Tunnell A = 2B
  (n = 52601, 52611, 52621, 52629, 52630, 52658, 52662, 52670, 52671, 52734, 52735, 52762, 52769, 52771, 52779, 52795), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints269
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (52601, true, 34683632, 13, 197438523996),
   (52611, true, 1482627, 1, 1804156704),
   (52621, true, 1912575289, 130, 74050944277413),
   (52629, true, 69680796, 1, 581660444610),
   (52630, false, 862011, 17, 14099023587),
   (52658, true, 229842, 1, 107259600),
   (52662, true, 86234025, 2, 800786402955),
   (52670, true, 29106066025, 142, 4962333632546325),
   (52671, false, 39204, 1, 6964650),
   (52734, true, 531250, 3, 173978000),
   (52735, true, 3872911135, 127, 235137439984200),
   (52762, false, 16696250, 23, 91392249600),
   (52769, true, 272801279789809, 57783, 3439993807527968533600),
   (52771, true, 55540443639380401, 295988, 13043801289619141526115735),
   (52779, false, 3873024, 13, 15812712720),
   (52795, true, 1065696025, 142, 1607073686325)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 16 := rfl

end CongruentPoints269

#print axioms CongruentPoints269.on_curve
#print axioms CongruentPoints269.indep
#print axioms CongruentPoints269.count
