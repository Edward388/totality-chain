/-
  bsd/CongruentPoints799.lean — T39 goal G856: points for congruent curves in 158601–158800 with Tunnell A = 2B
  (n = 158610, 158646, 158655, 158702, 158730, 158737, 158746, 158763, 158774, 158779, 158781, 158790), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints799
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (158610, true, 8221285, 7, 7686901475),
   (158646, true, 65203506, 19, 251685533160),
   (158655, true, 194145, 1, 49303800),
   (158702, true, 102402148096, 265, 32574380576706144),
   (158730, false, 30, 1, 869400),
   (158737, true, 4364584225, 83, 279149192987940),
   (158746, true, 429548, 1, 261594732),
   (158763, true, 99532059, 25, 77700838248),
   (158774, true, 447458, 1, 279838152),
   (158779, false, 40786283, 23, 468933568656),
   (158781, false, 144669, 1, 24890040),
   (158790, false, 70443264, 31, 1136123954784)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 12 := rfl

end CongruentPoints799

#print axioms CongruentPoints799.on_curve
#print axioms CongruentPoints799.indep
#print axioms CongruentPoints799.count
