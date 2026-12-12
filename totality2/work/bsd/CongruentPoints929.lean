/-
  bsd/CongruentPoints929.lean — T39 goal G878: points for congruent curves in 184601–184800 with Tunnell A = 2B
  (n = 184605, 184611, 184647, 184654, 184665, 184705, 184710, 184763, 184769), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints929
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (184605, true, 13421884, 5, 46173953098),
   (184611, false, 153503525, 237, 128459388902320),
   (184647, false, 72900, 1, 45804690),
   (184654, false, 35147873303, 1566, 84640773518788949),
   (184665, false, 14079, 1, 21847644),
   (184705, true, 12390196105, 47, 1378420319558100),
   (184710, true, 530160, 1, 361834200),
   (184763, true, 415937137, 24, 8200474230025),
   (184769, true, 9866339591329, 7300, 1972247042304556017)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 9 := rfl

end CongruentPoints929

#print axioms CongruentPoints929.on_curve
#print axioms CongruentPoints929.indep
#print axioms CongruentPoints929.count
