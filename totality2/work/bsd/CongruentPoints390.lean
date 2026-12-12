/-
  bsd/CongruentPoints390.lean — T39 goal G597: points for congruent curves in 76801–77000 with Tunnell A = 2B
  (n = 76830, 76834, 76843, 76845, 76846, 76861, 76870, 76937, 76954, 76958, 76962, 76970, 76994), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints390
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (76830, true, 41869386, 19, 202953880584),
   (76834, false, 784, 1, 2151240),
   (76843, true, 248768, 1, 118009320),
   (76845, true, 99405, 1, 19881000),
   (76846, false, 1182447, 4, 366469383),
   (76861, true, 1382589, 1, 1623183120),
   (76870, false, 74420, 1, 5252100),
   (76937, true, 3650640742225, 6831, 1265260902801550460),
   (76954, true, 1172446081, 92, 33380809068735),
   (76958, false, 260743, 2, 83552595),
   (76962, true, 4741926, 5, 9437787576),
   (76970, true, 4077045, 1, 8230777275),
   (76994, false, 7056, 1, 6440280)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 13 := rfl

end CongruentPoints390

#print axioms CongruentPoints390.on_curve
#print axioms CongruentPoints390.indep
#print axioms CongruentPoints390.count
