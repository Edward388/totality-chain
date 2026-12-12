/-
  bsd/CongruentPoints25.lean — T39 goal G77: points for congruent curves in 4401–4600 with Tunnell A = 2B
  (n = 4402, 4407, 4411, 4421, 4422, 4431, 4438, 4439, 4441, 4466, 4470, 4471, 4481, 4485, 4490, 4494, 4495, 4510, 4511, 4529, 4559, 4573, 4587, 4589, 4595), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints25
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (4402, true, 5202, 1, 199920),
   (4407, true, 56380128025, 1802, 12948767567811595),
   (4411, true, 1768811, 7, 2334830520),
   (4421, true, 1054446695340025, 213962, 33603599938804399279035),
   (4422, false, 578, 1, 105400),
   (4431, true, 1246588, 1, 1391815502),
   (4438, false, 1842183, 22, 1499296365),
   (4439, false, 55223, 47, 2304273216),
   (4441, true, 234322796761, 3720, 109457722573419491),
   (4466, true, 11397232, 47, 19267020696),
   (4470, true, 555025, 6, 395732825),
   (4471, true, 28158273, 64, 113502497823),
   (4481, false, 3969, 1, 131040),
   (4485, true, 2785185, 4, 4646616975),
   (4490, false, 78400, 37, 1720966800),
   (4494, true, 804972, 13, 239337756),
   (4495, true, 17798653134025, 50578, 57315669868659371325),
   (4510, false, 299290, 11, 249639000),
   (4511, true, 10284596569, 414, 1040040322257365),
   (4529, true, 9583, 1, 826728),
   (4559, false, 372287, 168, 78510053537),
   (4573, false, 6084, 5, 8904714),
   (4587, true, 57963, 1, 13911120),
   (4589, false, 2592100, 37, 9213480990),
   (4595, false, 3286234639, 1012, 193099514069559)]

theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
theorem count : pts.length = 25 := rfl

end CongruentPoints25

#print axioms CongruentPoints25.on_curve
#print axioms CongruentPoints25.indep
#print axioms CongruentPoints25.count
