/-
  bsd/CongruentPoints219.lean — T39 goal G286: points for congruent curves in 42601–42800 with Tunnell A = 2B
  (n = 42614, 42653, 42686, 42690, 42691, 42718, 42721, 42722, 42735, 42737, 42742, 42770, 42798), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints219
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (42614, true, 3751969, 2, 7260060015),
   (42653, true, 427939763757025, 48614, 8603561835886665379095),
   (42686, true, 95492863482025, 6042, 933036306016069605365),
   (42690, false, 9047687294, 817, 2570177128387904),
   (42691, true, 42343145261799001, 866500, 5693392354389047543073501),
   (42718, true, 348658363729, 2740, 80763174960713817),
   (42721, true, 3157729, 1, 5610770880),
   (42722, false, 14400, 1, 4826640),
   (42735, true, 13787865, 17, 22760583300),
   (42737, true, 2565074512225, 6503, 2915260663340502240),
   (42742, true, 49708, 1, 5657940),
   (42770, true, 59150, 1, 9937200),
   (42798, true, 5532492, 11, 4579705620)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 13 := rfl

end CongruentPoints219

#print axioms CongruentPoints219.on_curve
#print axioms CongruentPoints219.indep
#print axioms CongruentPoints219.count
