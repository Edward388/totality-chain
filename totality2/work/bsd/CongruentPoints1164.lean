/-
  bsd/CongruentPoints1164.lean — T39 goal G901: points for congruent curves in 231601–231800 with Tunnell A = 2B
  (n = 231602, 231610, 231679, 231686, 231693, 231694, 231710, 231738, 231745, 231785, 231790), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1164
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (231602, true, 1357225, 2, 1155541365),
   (231610, false, 38455210, 13, 45273214800),
   (231679, true, 11970329281, 31, 1309435200791040),
   (231686, true, 2302445821, 33, 109814783065975),
   (231693, false, 15286746783, 262, 542652741556695),
   (231694, true, 18809653, 9, 5476880267),
   (231710, false, 141376, 1, 69026832),
   (231738, false, 71548308, 47, 4287545166060),
   (231745, true, 17880199985428225, 50592, 2389568300939088907588225),
   (231785, true, 374229025, 9, 7230344254100),
   (231790, true, 146887249287025, 9454, 1762434809637554277225)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 11 := rfl

end CongruentPoints1164

#print axioms CongruentPoints1164.on_curve
#print axioms CongruentPoints1164.indep
#print axioms CongruentPoints1164.count
