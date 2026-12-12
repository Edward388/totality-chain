/-
  bsd/CongruentPoints780.lean — T39 goal G851: points for congruent curves in 154801–155000 with Tunnell A = 2B
  (n = 154815, 154830, 154835, 154882, 154886, 154887, 154910, 154986, 154990), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints780
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (154815, true, 223260, 1, 76009050),
   (154830, true, 22400809561, 344, 1928942208156509),
   (154835, true, 48215619, 5, 333716370972),
   (154882, true, 978650, 1, 955945320),
   (154886, true, 20902214, 7, 89040887760),
   (154887, true, 375002491632, 1481, 97240516356209220),
   (154910, true, 50079366764, 25, 11206949926493412),
   (154986, false, 61347, 1, 35252217),
   (154990, true, 512824867390, 741, 362151091104387200)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 9 := rfl

end CongruentPoints780

#print axioms CongruentPoints780.on_curve
#print axioms CongruentPoints780.indep
#print axioms CongruentPoints780.count
