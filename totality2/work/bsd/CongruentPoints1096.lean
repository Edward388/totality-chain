/-
  bsd/CongruentPoints1096.lean — T39 goal G895: points for congruent curves in 218001–218200 with Tunnell A = 2B
  (n = 218015, 218023, 218085, 218109, 218127, 218174), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1096
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (218015, true, 23909801755225, 10251, 33460293981648957200),
   (218023, true, 2173339350625, 913, 3192769594326834900),
   (218085, false, 37815939, 1493, 2989391904704016),
   (218109, true, 2339952, 1, 3563818236),
   (218127, true, 4406114076, 85, 273123139123926),
   (218174, false, 216482, 1, 12617808)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 6 := rfl

end CongruentPoints1096

#print axioms CongruentPoints1096.on_curve
#print axioms CongruentPoints1096.indep
#print axioms CongruentPoints1096.count
