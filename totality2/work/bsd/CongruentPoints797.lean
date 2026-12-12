/-
  bsd/CongruentPoints797.lean — T39 goal G856: points for congruent curves in 158201–158400 with Tunnell A = 2B
  (n = 158249, 158254, 158259, 158286, 158289, 158326, 158345, 158361, 158385, 158394, 158395), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints797
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (158249, true, 4053609, 5, 1778183148),
   (158254, true, 186897974, 5, 2554521508632),
   (158259, true, 325925997, 17, 5825855793024),
   (158286, true, 15442434922, 41, 1918709351618696),
   (158289, true, 160113, 1, 9643032),
   (158326, true, 289132, 1, 130088244),
   (158345, true, 5256975025, 118, 346014203815425),
   (158361, false, 53361, 1, 34442100),
   (158385, true, 1252815, 1, 1391014800),
   (158394, true, 147074406, 1, 1783632605040),
   (158395, true, 16689645, 1, 68179072500)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 11 := rfl

end CongruentPoints797

#print axioms CongruentPoints797.on_curve
#print axioms CongruentPoints797.indep
#print axioms CongruentPoints797.count
