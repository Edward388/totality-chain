/-
  bsd/CongruentPoints1032.lean — T39 goal G888: points for congruent curves in 205201–205400 with Tunnell A = 2B
  (n = 205205, 205226, 205230, 205233, 205234, 205249, 205257, 205265, 205303, 205387), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1032
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (205205, true, 464631475, 37, 7977305859600),
   (205226, true, 206082, 1, 8518056),
   (205230, false, 16664812820, 951, 23864071884715900),
   (205233, true, 314608, 1, 133745500),
   (205234, true, 5718962, 1, 13667717184),
   (205249, false, 5465207, 6, 11625200477),
   (205257, true, 2208508071025, 1266, 3245458061007340255),
   (205265, true, 721122546375625, 42021, 16741052114428606033000),
   (205303, true, 311647, 1, 130891740),
   (205387, false, 5004139, 5, 2573495484)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints1032

#print axioms CongruentPoints1032.on_curve
#print axioms CongruentPoints1032.indep
#print axioms CongruentPoints1032.count
