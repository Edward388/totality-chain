/-
  bsd/CongruentPoints982.lean — T39 goal G883: points for congruent curves in 195201–195400 with Tunnell A = 2B
  (n = 195234, 195261, 195266, 195270, 195286, 195306, 195313, 195330, 195351, 195353, 195398), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints982
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (195234, false, 85683, 1, 51350481),
   (195261, true, 546987, 1, 377889876),
   (195266, true, 14894882, 7, 44056277376),
   (195270, true, 92102350, 21, 313516399400),
   (195286, true, 5040954, 5, 2818453392),
   (195306, true, 405062322, 11, 8138463035976),
   (195313, false, 625, 1, 4882800),
   (195330, true, 598491120, 43, 11675065523400),
   (195351, true, 952577952001, 618, 926860939648349095),
   (195353, false, 5625, 1, 14645400),
   (195398, false, 107362786, 25, 603063233688)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 11 := rfl

end CongruentPoints982

#print axioms CongruentPoints982.on_curve
#print axioms CongruentPoints982.indep
#print axioms CongruentPoints982.count
