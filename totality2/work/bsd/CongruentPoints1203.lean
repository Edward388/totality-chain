/-
  bsd/CongruentPoints1203.lean — T39 goal G905: points for congruent curves in 239401–239600 with Tunnell A = 2B
  (n = 239486, 239511, 239530, 239538), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1203
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (239486, true, 4034751151561, 1068, 8085884165341478405),
   (239511, true, 7962696330625, 4949, 15193811320624822600),
   (239530, true, 337497770, 7, 6196459057200),
   (239538, true, 15696954, 5, 57486730392)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 4 := rfl

end CongruentPoints1203

#print axioms CongruentPoints1203.on_curve
#print axioms CongruentPoints1203.indep
#print axioms CongruentPoints1203.count
