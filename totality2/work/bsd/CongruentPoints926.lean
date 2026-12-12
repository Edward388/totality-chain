/-
  bsd/CongruentPoints926.lean — T39 goal G878: points for congruent curves in 184001–184200 with Tunnell A = 2B
  (n = 184002, 184030, 184051, 184099, 184114, 184129, 184145, 184146, 184195), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints926
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (184002, true, 2839225, 2, 4620554765),
   (184030, true, 3998470, 3, 7277215400),
   (184051, false, 15876, 1, 23103990),
   (184099, true, 21004415041, 154, 2977656837073785),
   (184114, true, 1996499903993, 3286, 259644878106835347),
   (184129, true, 1581921, 1, 1976128440),
   (184145, false, 184041, 1, 2654652),
   (184146, true, 1601390298, 53, 60648264633528),
   (184195, false, 108900, 1, 49023150)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 9 := rfl

end CongruentPoints926

#print axioms CongruentPoints926.on_curve
#print axioms CongruentPoints926.indep
#print axioms CongruentPoints926.count
