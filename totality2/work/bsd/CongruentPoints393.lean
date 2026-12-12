/-
  bsd/CongruentPoints393.lean — T39 goal G600: points for congruent curves in 77401–77600 with Tunnell A = 2B
  (n = 77401, 77406, 77415, 77421, 77423, 77430, 77449, 77461, 77466, 77486, 77495, 77590), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints393
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (77401, false, 24649, 5, 303774276),
   (77406, true, 212268, 1, 91062972),
   (77415, true, 70556640625, 409, 18423225172812500),
   (77421, true, 30426453, 1, 167832314748),
   (77423, true, 1890702151662025, 124754, 63352598884197977477955),
   (77430, true, 340605, 1, 193577175),
   (77449, true, 4443366494507701489, 7558531, 856048507240971346930089000),
   (77461, true, 23067900, 7, 109282881210),
   (77466, true, 1175628, 1, 1271920572),
   (77486, true, 328457, 2, 62305221),
   (77495, false, 39204, 1, 13235706),
   (77590, true, 79210, 1, 4485600)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 12 := rfl

end CongruentPoints393

#print axioms CongruentPoints393.on_curve
#print axioms CongruentPoints393.indep
#print axioms CongruentPoints393.count
