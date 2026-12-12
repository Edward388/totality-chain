/-
  bsd/CongruentPoints320.lean — T39 goal G396: points for congruent curves in 62801–63000 with Tunnell A = 2B
  (n = 62805, 62835, 62839, 62894, 62907, 62909, 62926, 62929, 62930, 62935, 62966, 62997), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints320
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (62805, true, 63600, 1, 2528100),
   (62835, true, 24090939, 17, 77701308588),
   (62839, true, 72361, 1, 9651720),
   (62894, true, 33522502, 23, 23733931416),
   (62907, true, 33822997, 23, 35175916880),
   (62909, false, 20681684243, 819, 5289531801919156),
   (62926, true, 64082, 1, 3067344),
   (62929, true, 35607982158719880625, 12471888, 204295415119322058167207261975),
   (62930, true, 8026445, 1, 22739007375),
   (62935, false, 4901821415, 1753, 13536153536310000),
   (62966, true, 2745649, 6, 2567181815),
   (62997, true, 5269203291, 265, 207775862401536)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 12 := rfl

end CongruentPoints320

#print axioms CongruentPoints320.on_curve
#print axioms CongruentPoints320.indep
#print axioms CongruentPoints320.count
