/-
  bsd/CongruentPoints57.lean — T39 goal G111: points for congruent curves in 10601–10800 with Tunnell A = 2B
  (n = 10601, 10605, 10614, 10615, 10619, 10621, 10623, 10626, 10630, 10635, 10645, 10649, 10653, 10671, 10679, 10686, 10695, 10699, 10727, 10730, 10735, 10741, 10759, 10777, 10785, 10790), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints57
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (10601, false, 9801, 1, 399960),
   (10605, true, 255025, 4, 96144425),
   (10614, true, 215818, 1, 100139552),
   (10615, true, 15304906369, 1147, 774700646626872),
   (10619, true, 395641, 6, 64117115),
   (10621, false, 4486147, 1291, 37493383111332),
   (10623, false, 8100, 1, 618570),
   (10626, true, 35574, 1, 6403320),
   (10630, false, 69620, 7, 136201500),
   (10635, false, 582135, 38, 11708581725),
   (10645, false, 508805, 7, 81919200),
   (10649, true, 4930487, 7, 10886515296),
   (10653, true, 19271277, 29, 74901029940),
   (10671, true, 560019020007841, 48685, 13239170609658571169236),
   (10679, true, 302166791809, 4170, 131032986503435623),
   (10686, true, 1208064, 7, 1196601120),
   (10695, true, 97216, 3, 4251464),
   (10699, true, 10933, 1, 235248),
   (10727, true, 5465313, 16, 11046824145),
   (10730, true, 16650, 1, 1642800),
   (10735, true, 350596152469369, 154845, 4457251624537755571528),
   (10741, true, 1259388, 1, 1413264762),
   (10759, true, 23548, 1, 3214302),
   (10777, true, 6134805625, 606, 367146563887675),
   (10785, true, 57660, 1, 13601250),
   (10790, true, 714025, 8, 153405525)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 26 := rfl

end CongruentPoints57

#print axioms CongruentPoints57.on_curve
#print axioms CongruentPoints57.indep
#print axioms CongruentPoints57.count
