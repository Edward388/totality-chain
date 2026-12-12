/-
  bsd/CongruentPoints820.lean — T39 goal G858: points for congruent curves in 162801–163000 with Tunnell A = 2B
  (n = 162805, 162806, 162830, 162833, 162854, 162869, 162870, 162897, 162942, 162955), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints820
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (162805, true, 202005, 1, 53747400),
   (162806, true, 9326458, 3, 28128597328),
   (162830, true, 258010880, 31, 3295157460000),
   (162833, true, 44413455025, 508, 3030351635821545),
   (162854, true, 17682361612, 267, 1773514232306236),
   (162869, true, 3348275, 1, 6119518860),
   (162870, true, 167445, 1, 15907275),
   (162897, false, 23038871775, 4663, 537607518073097760),
   (162942, true, 11018826, 5, 33985309176),
   (162955, true, 217971, 1, 67587156)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints820

#print axioms CongruentPoints820.on_curve
#print axioms CongruentPoints820.indep
#print axioms CongruentPoints820.count
