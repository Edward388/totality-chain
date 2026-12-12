/-
  bsd/CongruentPoints921.lean — T39 goal G877: points for congruent curves in 183001–183200 with Tunnell A = 2B
  (n = 183009, 183011, 183029, 183039, 183074, 183085, 183090, 183135), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints921
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (183009, true, 25186236, 11, 60220100430),
   (183011, true, 30181777, 12, 80821964089),
   (183029, false, 114418997, 31, 1428953792112),
   (183039, true, 15351045277681, 3523, 59483752629935515660),
   (183074, true, 53001072, 17, 22809552744),
   (183085, false, 121835, 1, 47701500),
   (183090, true, 10685040, 7, 18971389800),
   (183135, true, 13616579704225, 8319, 18369350329950848800)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 8 := rfl

end CongruentPoints921

#print axioms CongruentPoints921.on_curve
#print axioms CongruentPoints921.indep
#print axioms CongruentPoints921.count
