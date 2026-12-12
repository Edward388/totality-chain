/-
  bsd/CongruentPoints810.lean — T39 goal G857: points for congruent curves in 160801–161000 with Tunnell A = 2B
  (n = 160805, 160815, 160823, 160838, 160847, 160854, 160906, 160999), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints810
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (160805, false, 129600, 1, 34270200),
   (160815, true, 525625, 1, 362804500),
   (160823, false, 3786916, 5, 2628390198),
   (160838, true, 184487780358, 103, 79237877185106640),
   (160847, true, 255025, 1, 99941520),
   (160854, false, 403202, 3, 882881272),
   (160906, true, 48132652, 17, 86188110036),
   (160999, true, 612999824240960809, 310803, 479789465115904136898721100)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 8 := rfl

end CongruentPoints810

#print axioms CongruentPoints810.on_curve
#print axioms CongruentPoints810.indep
#print axioms CongruentPoints810.count
