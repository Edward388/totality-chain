/-
  bsd/CongruentPoints795.lean — T39 goal G855: points for congruent curves in 157801–158000 with Tunnell A = 2B
  (n = 157805, 157809, 157814, 157830, 157863, 157865, 157879, 157890, 157929, 157935, 157937, 157945, 157961, 157967, 157998), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints795
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (157805, false, 3556996, 5, 3218264742),
   (157809, false, 6959504, 55, 1259215710956),
   (157814, true, 6086764, 1, 15011831220),
   (157830, false, 156816, 1, 7073352),
   (157863, true, 207029550025, 253, 94087212535030780),
   (157865, true, 1675712127049, 1717, 2083857891307321932),
   (157879, true, 16945778739458209, 58311, 2204825765950578957124220),
   (157890, true, 14578510, 3, 55398338000),
   (157929, true, 266603367, 7, 4351263813504),
   (157935, true, 288309933025, 1293, 62164371064231900),
   (157937, true, 1280955394849, 2845, 92490137229141132),
   (157945, true, 8773744, 3, 25644911572),
   (157961, true, 5869258344877225, 38632, 449287387369434568977045),
   (157967, true, 47726956225, 73, 10425047509443840),
   (157998, false, 422331, 5, 2552239053)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 15 := rfl

end CongruentPoints795

#print axioms CongruentPoints795.on_curve
#print axioms CongruentPoints795.indep
#print axioms CongruentPoints795.count
