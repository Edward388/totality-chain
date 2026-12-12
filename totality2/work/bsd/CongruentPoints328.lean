/-
  bsd/CongruentPoints328.lean — T39 goal G411: points for congruent curves in 64401–64600 with Tunnell A = 2B
  (n = 64415, 64429, 64437, 64454, 64478, 64491, 64498, 64505, 64519, 64534, 64554, 64586, 64590, 64599), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints328
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (64415, true, 70785, 1, 7807800),
   (64429, false, 19728859, 23, 123446123220),
   (64437, false, 1272384, 5, 1114449336),
   (64454, true, 15696954, 1, 62189836800),
   (64478, false, 969127, 46, 134309462595),
   (64491, true, 2301289, 2, 3469052845),
   (64498, true, 190400, 1, 78168720),
   (64505, false, 1432809, 5, 885794364),
   (64519, true, 57088978489, 763, 10272245206176780),
   (64534, true, 22269929, 10, 100584808533),
   (64554, true, 247254, 1, 118681920),
   (64586, true, 65478508, 1, 529843915188),
   (64590, true, 86640, 1, 16997400),
   (64599, true, 182381097721, 270, 77861884739483269)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 14 := rfl

end CongruentPoints328

#print axioms CongruentPoints328.on_curve
#print axioms CongruentPoints328.indep
#print axioms CongruentPoints328.count
