/-
  bsd/CongruentPoints889.lean — T39 goal G874: points for congruent curves in 176601–176800 with Tunnell A = 2B
  (n = 176630, 176649, 176655, 176669, 176719, 176722, 176793), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints889
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (176630, true, 30417930, 7, 160828153200),
   (176649, true, 17744892, 7, 65253613986),
   (176655, true, 707412217223404081, 1346271, 530558490357122929473353696),
   (176669, true, 11300625, 4, 36780994425),
   (176719, false, 54359375, 24, 634508779625),
   (176722, false, 13363406, 15, 136900694672),
   (176793, true, 101129587337176225, 419377, 30602239824057679423983140)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 7 := rfl

end CongruentPoints889

#print axioms CongruentPoints889.on_curve
#print axioms CongruentPoints889.indep
#print axioms CongruentPoints889.count
