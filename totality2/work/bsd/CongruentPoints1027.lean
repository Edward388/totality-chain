/-
  bsd/CongruentPoints1027.lean — T39 goal G888: points for congruent curves in 204201–204400 with Tunnell A = 2B
  (n = 204270, 204274, 204279, 204289, 204306, 204314, 204329, 204358, 204386, 204391), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1027
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (204270, false, 36353295, 16, 226644014025),
   (204274, true, 376768, 1, 194324592),
   (204279, true, 2566044603883230625, 661689, 4108017951347646476502638900),
   (204289, false, 65025, 1, 49384320),
   (204306, false, 161957464338, 1961, 309390879394707696),
   (204314, true, 234432, 1, 55658064),
   (204329, true, 42041894932751232649, 14286560, 34454334655757105872080886107),
   (204358, true, 581900, 1, 415613220),
   (204386, true, 368186, 1, 185825640),
   (204391, true, 66638841025, 99, 17194709182954760)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints1027

#print axioms CongruentPoints1027.on_curve
#print axioms CongruentPoints1027.indep
#print axioms CongruentPoints1027.count
