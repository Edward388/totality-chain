/-
  bsd/CongruentPoints625.lean — T39 goal G820: points for congruent curves in 123801–124000 with Tunnell A = 2B
  (n = 123805, 123806, 123814, 123830, 123838, 123846, 123855, 123861, 123870, 123879, 123915, 123933, 123946, 123977), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints625
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (123805, true, 44882563308025, 902, 300687507099915440325),
   (123806, true, 124002, 1, 2454144),
   (123814, true, 61876062, 1, 486724412376),
   (123830, true, 16689645, 11, 30032088975),
   (123838, false, 16038, 1, 15550920),
   (123846, false, 1971216, 5, 3352137048),
   (123855, true, 9166305, 7, 20797952400),
   (123861, false, 116964, 1, 13938210),
   (123870, false, 8670, 1, 11505600),
   (123879, true, 16203159, 11, 24768438660),
   (123915, false, 48579843125, 2703, 199258979763437000),
   (123933, false, 6023667, 7, 1890504720),
   (123946, false, 121104, 1, 9183720),
   (123977, true, 158886025, 17, 1951172017080)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 14 := rfl

end CongruentPoints625

#print axioms CongruentPoints625.on_curve
#print axioms CongruentPoints625.indep
#print axioms CongruentPoints625.count
