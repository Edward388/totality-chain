/-
  bsd/CongruentPoints627.lean — T39 goal G821: points for congruent curves in 124201–124400 with Tunnell A = 2B
  (n = 124230, 124241, 124243, 124246, 124278, 124293, 124319, 124321), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints627
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (124230, true, 4131405, 1, 8393637825),
   (124241, true, 62493223, 3, 493946434592),
   (124243, false, 129008943, 232, 75941116250265),
   (124246, true, 6012937, 6, 9854072389),
   (124278, true, 4271421, 5, 6058020969),
   (124293, false, 507, 1, 2798640),
   (124319, true, 6462598896, 97, 510949366938660),
   (124321, false, 1943705727, 164, 119951887023423)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 8 := rfl

end CongruentPoints627

#print axioms CongruentPoints627.on_curve
#print axioms CongruentPoints627.indep
#print axioms CongruentPoints627.count
