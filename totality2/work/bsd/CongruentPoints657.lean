/-
  bsd/CongruentPoints657.lean — T39 goal G836: points for congruent curves in 130201–130400 with Tunnell A = 2B
  (n = 130215, 130219, 130226, 130245, 130262, 130305, 130310, 130385, 130390), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints657
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (130215, true, 137362890625, 159, 50895499290287500),
   (130219, true, 257399307, 31, 3608729654376),
   (130226, true, 74337196, 15, 589039297244),
   (130245, false, 5479011, 7, 7660453212),
   (130262, false, 33462, 1, 23028720),
   (130305, true, 133225, 1, 10125100),
   (130310, true, 1816686144025, 3686, 548801232792682275),
   (130385, false, 5776, 1, 9899532),
   (130390, true, 187850, 1, 58609200)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 9 := rfl

end CongruentPoints657

#print axioms CongruentPoints657.on_curve
#print axioms CongruentPoints657.indep
#print axioms CongruentPoints657.count
