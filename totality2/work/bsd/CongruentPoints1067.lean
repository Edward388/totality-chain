/-
  bsd/CongruentPoints1067.lean — T39 goal G892: points for congruent curves in 212201–212400 with Tunnell A = 2B
  (n = 212205, 212214, 212217, 212257, 212298, 212313, 212361, 212369), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1067
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (212205, false, 1316, 5, 192452498),
   (212214, true, 2068578, 1, 2959445592),
   (212217, true, 5823063481, 165, 55412952151004),
   (212257, true, 279775, 1, 96407520),
   (212298, true, 3067624428, 119, 33788605409460),
   (212313, false, 119025, 1, 60655140),
   (212361, true, 26073756, 11, 22590586170),
   (212369, true, 575889461303809, 41817, 10562785107119085084400)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 8 := rfl

end CongruentPoints1067

#print axioms CongruentPoints1067.on_curve
#print axioms CongruentPoints1067.indep
#print axioms CongruentPoints1067.count
