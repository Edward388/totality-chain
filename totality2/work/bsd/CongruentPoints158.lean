/-
  bsd/CongruentPoints158.lean — T39 goal G220: points for congruent curves in 30401–30600 with Tunnell A = 2B
  (n = 30414, 30415, 30435, 30446, 30463, 30470, 30471, 30485, 30490, 30495, 30506, 30511, 30529, 30530, 30531, 30545, 30566, 30570, 30583, 30590, 30595, 30597), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints158
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (30414, true, 112501386, 1, 1193264700840),
   (30415, true, 38236, 1, 4530966),
   (30435, false, 1368900, 1013, 36540800577450),
   (30446, false, 116714, 3, 84696040),
   (30463, true, 30970720225, 497, 5287069109768160),
   (30470, true, 6970480, 9, 17211015800),
   (30471, false, 280838148, 757, 292583841988626),
   (30485, true, 3553225, 8, 5597799675),
   (30490, true, 59290, 1, 12381600),
   (30495, true, 9788895, 13, 26038460700),
   (30506, true, 16239006, 5, 65367170904),
   (30511, true, 12021954318361, 17135, 27798026743580915484),
   (30529, true, 105848561322529, 54607, 555615845697354475440),
   (30530, true, 83205, 1, 22326675),
   (30531, true, 67924240231120849, 1196952, 13543301251229134158320615),
   (30545, true, 14958513025, 418, 1709096452486425),
   (30566, false, 25322146, 575, 50853774044808),
   (30570, true, 6230166, 1, 15550494336),
   (30583, true, 42055225, 23, 251740073640),
   (30590, true, 1392489, 2, 1636833387),
   (30595, true, 18313555100, 757, 716086945449150),
   (30597, true, 51772, 1, 9502570)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 22 := rfl

end CongruentPoints158

#print axioms CongruentPoints158.on_curve
#print axioms CongruentPoints158.indep
#print axioms CongruentPoints158.count
