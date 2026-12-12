/-
  bsd/CongruentPoints228.lean — T39 goal G297: points for congruent curves in 44401–44600 with Tunnell A = 2B
  (n = 44419, 44426, 44429, 44445, 44446, 44449, 44455, 44462, 44471, 44485, 44486, 44489, 44511, 44545, 44569, 44574, 44578, 44581, 44591, 44597), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints228
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (44419, true, 5397337229089, 984, 12538787493534647345),
   (44426, true, 4318537, 6, 8336270501),
   (44429, true, 52371, 1, 6345240),
   (44445, false, 39605, 1, 4013900),
   (44446, true, 1873473825001, 1716, 2558050562298965365),
   (44449, false, 2666689, 17, 20520147360),
   (44455, true, 234259095525625, 5963, 3585376817295096148500),
   (44462, false, 4245698, 323, 9558030382320),
   (44471, true, 168129422059729, 59235, 811754487752527659808),
   (44485, false, 15671151, 20, 33366172743),
   (44486, true, 45253, 1, 1764867),
   (44489, true, 9167990681161, 2832, 27738443008957033925),
   (44511, true, 35889647862770689, 274657, 6769315090808850816276040),
   (44545, false, 10286271, 16, 15788164833),
   (44569, false, 2930263, 23, 40046215104),
   (44574, true, 30575142, 11, 166413442104),
   (44578, true, 49600, 1, 4843440),
   (44581, true, 459822019658521, 40050, 9740216027923149743819),
   (44591, true, 3935387055961, 2385, 7790713922480027084),
   (44597, true, 463772, 1, 314368830)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 20 := rfl

end CongruentPoints228

#print axioms CongruentPoints228.on_curve
#print axioms CongruentPoints228.indep
#print axioms CongruentPoints228.count
