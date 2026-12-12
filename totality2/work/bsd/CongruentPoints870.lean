/-
  bsd/CongruentPoints870.lean — T39 goal G872: points for congruent curves in 172801–173000 with Tunnell A = 2B
  (n = 172805, 172815, 172830, 172855, 172894, 172939, 172941, 172965, 172985), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints870
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (172805, true, 1586899, 3, 397284832),
   (172815, true, 235225, 1, 77396300),
   (172830, true, 10549470, 7, 20432170800),
   (172855, true, 5976063025, 22, 461934279247425),
   (172894, false, 216626586383, 1836, 251822903971775689),
   (172939, true, 745406030161, 174, 643544582097340495),
   (172941, false, 42891, 1, 34697340),
   (172965, false, 80375360, 23, 391994317000),
   (172985, false, 1478656, 5, 4941803328)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 9 := rfl

end CongruentPoints870

#print axioms CongruentPoints870.on_curve
#print axioms CongruentPoints870.indep
#print axioms CongruentPoints870.count
