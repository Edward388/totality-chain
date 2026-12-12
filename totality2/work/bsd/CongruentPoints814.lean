/-
  bsd/CongruentPoints814.lean — T39 goal G857: points for congruent curves in 161601–161800 with Tunnell A = 2B
  (n = 161605, 161653, 161655, 161665, 161670, 161690, 161709, 161710, 161745, 161755, 161758, 161759, 161790), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints814
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (161605, true, 1854405, 1, 2515657200),
   (161653, true, 7761765937783225, 17874, 683803310958064431461915),
   (161655, true, 1581540153649, 3082, 476325979260793793),
   (161665, true, 50517240865, 309, 10811240806593500),
   (161670, false, 49011, 1, 34106913),
   (161690, true, 22733614, 5, 106666116888),
   (161709, false, 1235475, 11, 21705464340),
   (161710, true, 2182543960467025, 28402, 101781161828510277975225),
   (161745, true, 135300766447875625, 78234, 49766690356556519265045875),
   (161755, true, 6584380, 3, 16477410950),
   (161758, true, 3323042, 1, 6050462880),
   (161759, true, 656903, 1, 516022572),
   (161790, true, 29906160, 7, 157695478200)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 13 := rfl

end CongruentPoints814

#print axioms CongruentPoints814.on_curve
#print axioms CongruentPoints814.indep
#print axioms CongruentPoints814.count
