/-
  bsd/CongruentPoints1204.lean — T39 goal G905: points for congruent curves in 239601–239800 with Tunnell A = 2B
  (n = 239605, 239618, 239655, 239669, 239673, 239686, 239694, 239730, 239763, 239795), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1204
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (239605, true, 96507144678025, 19758, 233410586573467679075),
   (239618, true, 12286790973590159569, 6402270, 25877000951642538476087834503),
   (239655, true, 50199846484225, 5372, 352283546082935390975),
   (239669, true, 3371220954127011049, 216580, 6189825584097078432082200843),
   (239673, true, 247616448, 7, 3892066281720),
   (239686, false, 17908, 1, 31985316),
   (239694, true, 15701413, 3, 61626845917),
   (239730, true, 157934124, 25, 627577564068),
   (239763, false, 705600, 13, 34031594520),
   (239795, true, 11904245, 1, 41064321900)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints1204

#print axioms CongruentPoints1204.on_curve
#print axioms CongruentPoints1204.indep
#print axioms CongruentPoints1204.count
