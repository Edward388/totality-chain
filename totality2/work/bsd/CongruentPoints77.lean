/-
  bsd/CongruentPoints77.lean — T39 goal G131: points for congruent curves in 14201–14400 with Tunnell A = 2B
  (n = 14209, 14214, 14245, 14271, 14273, 14281, 14289, 14321, 14322, 14326, 14335, 14351, 14367, 14385, 14393, 14394), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints77
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (14209, true, 356794321, 138, 4392652533425),
   (14214, true, 1105150, 1, 1161705160),
   (14245, false, 47242895, 1266, 156926824496225),
   (14271, true, 15975, 1, 907380),
   (14273, true, 924402303880225, 254129, 2118523266781074260640),
   (14281, false, 169, 1, 185640),
   (14289, true, 10018833, 17, 28893077928),
   (14321, false, 1521, 1, 555360),
   (14322, true, 380556, 5, 79536204),
   (14326, true, 142129, 2, 49034505),
   (14335, true, 628849, 6, 284965343),
   (14351, true, 83748308449, 2332, 8791646110647855),
   (14367, true, 6716483849580649, 461390, 490062513405036730022893),
   (14385, true, 18769, 1, 1651672),
   (14393, false, 603729, 65, 47247371556),
   (14394, true, 14406, 1, 70560)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 16 := rfl

end CongruentPoints77

#print axioms CongruentPoints77.on_curve
#print axioms CongruentPoints77.indep
#print axioms CongruentPoints77.count
