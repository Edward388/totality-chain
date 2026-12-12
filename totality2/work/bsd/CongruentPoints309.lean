/-
  bsd/CongruentPoints309.lean — T39 goal G384: points for congruent curves in 60601–60800 with Tunnell A = 2B
  (n = 60630, 60634, 60635, 60639, 60645, 60655, 60695, 60697, 60699, 60721, 60722, 60729, 60781, 60791), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints309
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (60630, true, 4345150, 3, 8985770200),
   (60634, true, 635166, 1, 503898360),
   (60635, true, 764725, 3, 468482300),
   (60639, true, 146247, 1, 50893956),
   (60645, true, 1156155, 1, 1241440200),
   (60655, true, 8853963264721, 11877, 6775123913775815156),
   (60695, true, 2961916, 3, 5010080914),
   (60697, true, 77372, 1, 13346670),
   (60699, false, 266256, 13, 5291412300),
   (60721, false, 21689, 3, 80419040),
   (60722, true, 9691990225, 96, 952564290866585),
   (60729, false, 48515031, 35, 392820039828),
   (60781, true, 63504973, 31, 198600912552),
   (60791, true, 3405135780601, 5031, 5605409027754514720)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 14 := rfl

end CongruentPoints309

#print axioms CongruentPoints309.on_curve
#print axioms CongruentPoints309.indep
#print axioms CongruentPoints309.count
