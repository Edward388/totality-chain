/-
  bsd/CongruentPoints1205.lean — T39 goal G905: points for congruent curves in 239801–240000 with Tunnell A = 2B
  (n = 239830, 239835, 239887, 239909, 239910, 239919, 239938, 239946, 239954, 239955, 239970, 239982), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1205
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (239830, true, 41740533025, 258, 7879451869111825),
   (239835, false, 2558535, 76, 2215821064275),
   (239887, false, 46170368, 33, 1747130009840),
   (239909, true, 30629116, 5, 166230775914),
   (239910, true, 951390, 1, 897989400),
   (239919, true, 458227056156, 299, 309845212553941290),
   (239938, true, 25020738, 1, 125149812480),
   (239946, true, 247254, 1, 29670480),
   (239954, false, 283866652564, 1321, 164004726791201340),
   (239955, true, 2799227364675625, 87584, 111578295417258217959125),
   (239970, false, 6072020, 7, 24812576900),
   (239982, true, 33166725, 1, 191004023565)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 12 := rfl

end CongruentPoints1205

#print axioms CongruentPoints1205.on_curve
#print axioms CongruentPoints1205.indep
#print axioms CongruentPoints1205.count
