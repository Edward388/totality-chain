/-
  bsd/CongruentPoints905.lean — T39 goal G875: points for congruent curves in 179801–180000 with Tunnell A = 2B
  (n = 179809, 179831, 179837, 179859, 179894, 179914, 179930, 179931, 179935, 179945, 179949, 179970, 179998), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints905
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (179809, true, 3898559, 1, 7689423000),
   (179831, true, 51857685639, 41, 11808978094934760),
   (179837, false, 33184676, 45, 2089114452082),
   (179859, true, 206784, 1, 46397160),
   (179894, true, 187850, 1, 23443680),
   (179914, false, 21602531, 155, 20089783207047),
   (179930, true, 256880, 1, 92921400),
   (179931, true, 388917841, 6, 7668784873295),
   (179935, true, 90274408849, 669, 12256597542070468),
   (179945, true, 198505, 1, 37340400),
   (179949, false, 4100, 3, 103700890),
   (179970, true, 15423429, 1, 60567805683),
   (179998, true, 185150, 1, 18663120)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 13 := rfl

end CongruentPoints905

#print axioms CongruentPoints905.on_curve
#print axioms CongruentPoints905.indep
#print axioms CongruentPoints905.count
