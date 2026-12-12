/-
  bsd/CongruentPoints821.lean — T39 goal G858: points for congruent curves in 163001–163200 with Tunnell A = 2B
  (n = 163038, 163087, 163105, 163137, 163139, 163149, 163165, 163191, 163194), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints821
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (163038, false, 61206, 5, 1008270072),
   (163087, true, 2640625, 1, 4282824000),
   (163105, true, 814286691842323174225, 18574692, 23180693300348991634880263751975),
   (163137, false, 111519759, 80, 10962679913289),
   (163139, true, 2617317, 1, 4226094516),
   (163149, true, 917301, 1, 864545220),
   (163165, true, 1926453677218225, 45402, 83256068474502130239425),
   (163191, false, 203978775, 53, 5863089452220),
   (163194, true, 522150, 1, 358403760)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 9 := rfl

end CongruentPoints821

#print axioms CongruentPoints821.on_curve
#print axioms CongruentPoints821.indep
#print axioms CongruentPoints821.count
