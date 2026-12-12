/-
  bsd/CongruentPoints345.lean — T39 goal G461: points for congruent curves in 67801–68000 with Tunnell A = 2B
  (n = 67802, 67805, 67809, 67827, 67830, 67845, 67859, 67871, 67874, 67879, 67893, 67894, 67899, 67909, 67921, 67942, 67974, 67983, 67990), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints345
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (67802, true, 11397232, 3, 38421623240),
   (67805, true, 1687805, 1, 2190951000),
   (67809, true, 4125127543681, 6150, 6562167711620223079),
   (67827, true, 84525, 1, 14663880),
   (67830, true, 93100, 1, 19457900),
   (67845, false, 605, 1, 1668700),
   (67859, false, 258696581, 97, 9388725617700),
   (67871, true, 1402824008905586089, 1767345, 1642435010559394978730417812),
   (67874, false, 5164898, 17, 43006096896),
   (67879, false, 63504, 1, 6041700),
   (67893, true, 32899008, 13, 176852729880),
   (67894, true, 124002, 1, 36539256),
   (67899, false, 28224, 1, 10374840),
   (67909, true, 80627099, 17, 702196509840),
   (67921, true, 30190993, 17, 126040677672),
   (67942, true, 445256609, 20, 9377888940273),
   (67974, false, 3174, 1, 3825360),
   (67983, true, 147033, 1, 49991220),
   (67990, true, 5882890, 9, 5017407200)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 19 := rfl

end CongruentPoints345

#print axioms CongruentPoints345.on_curve
#print axioms CongruentPoints345.indep
#print axioms CongruentPoints345.count
