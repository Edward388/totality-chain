/-
  bsd/CongruentPoints229.lean — T39 goal G298: points for congruent curves in 44601–44800 with Tunnell A = 2B
  (n = 44605, 44655, 44670, 44679, 44702, 44713, 44714, 44718, 44731, 44747, 44759, 44783, 44790, 44799), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints229
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (44605, true, 228279614655625, 54302, 2819027762181380923875),
   (44655, true, 71797380720, 581, 18809359176804300),
   (44670, false, 24498487220, 853, 3343169041887500),
   (44679, true, 46599425161, 595, 9462140984019284),
   (44702, true, 252350, 1, 124761840),
   (44713, false, 1205604, 365, 6540664454694),
   (44714, false, 15643975, 22, 59146986765),
   (44718, false, 3552500, 11, 7692542900),
   (44731, true, 1155604721, 160, 5281378913481),
   (44747, true, 2355525, 7, 1321143720),
   (44759, true, 46332, 1, 2576574),
   (44783, false, 174724, 5, 462248226),
   (44790, false, 5184, 5, 80621136),
   (44799, true, 1582846225, 122, 57113241890705)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 14 := rfl

end CongruentPoints229

#print axioms CongruentPoints229.on_curve
#print axioms CongruentPoints229.indep
#print axioms CongruentPoints229.count
