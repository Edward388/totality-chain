/-
  bsd/CongruentPoints823.lean — T39 goal G858: points for congruent curves in 163401–163600 with Tunnell A = 2B
  (n = 163426, 163438, 163455, 163457, 163470, 163495, 163502, 163522, 163590, 163595), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints823
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (163426, false, 38036642, 17, 172675504512),
   (163438, true, 4864684, 5, 5823026748),
   (163455, false, 93636, 1, 40996962),
   (163457, true, 10573087, 3, 34045340140),
   (163470, true, 1928205, 1, 2667862575),
   (163495, true, 21271098011361025, 356454, 667040990790547873876825),
   (163502, false, 4698, 1, 11202120),
   (163522, false, 28322, 1, 27103440),
   (163590, true, 176890, 1, 28302400),
   (163595, true, 825420082515625, 69982, 5702158673983261498125)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints823

#print axioms CongruentPoints823.on_curve
#print axioms CongruentPoints823.indep
#print axioms CongruentPoints823.count
