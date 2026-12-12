/-
  bsd/CongruentPoints894.lean — T39 goal G874: points for congruent curves in 177601–177800 with Tunnell A = 2B
  (n = 177630, 177645, 177670, 177682, 177689, 177694, 177711, 177745, 177774, 177790, 177794), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints894
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (177630, true, 6785466, 1, 17669353464),
   (177645, true, 1039155, 1, 1043710200),
   (177670, true, 31191922870, 93, 5502189683785600),
   (177682, false, 102335488, 47, 3833232406080),
   (177689, true, 19565575129, 308, 1389488027346915),
   (177694, false, 8038388, 9, 33850606924),
   (177711, true, 114340249, 22, 805574531125),
   (177745, true, 6826890625, 142, 480086232185625),
   (177774, false, 61347, 1, 41326857),
   (177790, true, 41961474025, 462, 3668377358813525),
   (177794, true, 85072005491497249, 124614, 24799971250315453594791185)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 11 := rfl

end CongruentPoints894

#print axioms CongruentPoints894.on_curve
#print axioms CongruentPoints894.indep
#print axioms CongruentPoints894.count
