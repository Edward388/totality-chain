/-
  bsd/CongruentPoints23.lean — T39 goal G75: points for congruent curves in 4001–4200 with Tunnell A = 2B
  (n = 4002, 4010, 4015, 4017, 4030, 4033, 4038, 4045, 4053, 4061, 4069, 4070, 4071, 4102, 4103, 4111, 4119, 4121, 4123, 4134, 4142, 4151, 4154, 4173, 4179, 4182, 4190, 4199), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints23
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (4002, true, 4243686, 5, 8739651816),
   (4010, true, 160801, 2, 64159599),
   (4015, true, 5329, 1, 255792),
   (4017, true, 413751, 5, 258180624),
   (4030, true, 24986, 1, 3897816),
   (4033, true, 231361, 5, 100161516),
   (4038, true, 18150, 1, 2383920),
   (4045, true, 363253317025, 9078, 86989264070258825),
   (4053, true, 5475603, 1, 12812911020),
   (4061, false, 93316975, 152, 94222768185),
   (4069, true, 12493, 1, 1320228),
   (4070, false, 11421971, 97, 123531172017),
   (4071, false, 57344543, 232, 1601462505041),
   (4102, false, 1132490708, 673, 49565368281780),
   (4103, true, 139129, 5, 35060508),
   (4111, true, 28133017441, 487, 4715888208420480),
   (4119, true, 41851748929, 2905, 4768388283404908),
   (4121, false, 2689600, 29, 3584648040),
   (4123, true, 451612, 9, 204301090),
   (4134, true, 4293, 1, 75843),
   (4142, false, 29897222, 221, 1093993619640),
   (4151, true, 133775980469412121, 438073, 48928230975662558453058840),
   (4154, true, 8978, 1, 754152),
   (4173, true, 469026731850625, 3466, 10157723599336682551975),
   (4179, true, 5821347, 23, 12993246504),
   (4182, false, 74498, 19, 411560920),
   (4190, true, 1755610, 9, 2282293000),
   (4199, true, 4225, 1, 30420)]

theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
theorem count : pts.length = 28 := rfl

end CongruentPoints23

#print axioms CongruentPoints23.on_curve
#print axioms CongruentPoints23.indep
#print axioms CongruentPoints23.count
