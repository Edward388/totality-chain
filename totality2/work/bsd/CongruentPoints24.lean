/-
  bsd/CongruentPoints24.lean — T39 goal G76: points for congruent curves in 4201–4400 with Tunnell A = 2B
  (n = 4206, 4207, 4218, 4223, 4238, 4242, 4245, 4249, 4255, 4258, 4270, 4279, 4285, 4287, 4290, 4301, 4305, 4318, 4319, 4326, 4334, 4366, 4370, 4379, 4381, 4382, 4389, 4390, 4399), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints24
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (4206, true, 2948406, 5, 5059464696),
   (4207, true, 180625, 1, 76744800),
   (4218, true, 4332, 1, 64980),
   (4223, true, 2387788225, 287, 115434572121840),
   (4238, true, 345397, 9, 22450805),
   (4242, true, 3366006, 5, 6172437096),
   (4245, true, 3604005, 29, 937041300),
   (4249, true, 243049, 7, 61822200),
   (4255, true, 1147677214438225, 505143, 12599408331088103353400),
   (4258, false, 78400, 17, 343857360),
   (4270, true, 93025, 4, 19256175),
   (4279, true, 3783025, 14, 7174885215),
   (4285, false, 2965284, 29, 3526375314),
   (4287, true, 76063985209, 2210, 20167766230904677),
   (4290, true, 59290, 1, 14399000),
   (4301, true, 9793377, 38, 23696707881),
   (4305, true, 42025, 2, 7858675),
   (4318, true, 249218, 7, 65742720),
   (4319, true, 5887, 1, 306936),
   (4326, true, 3119046, 23, 3742855200),
   (4334, true, 853798, 1, 788909352),
   (4366, false, 30103348, 817, 15988660196916),
   (4370, true, 23805, 1, 3610425),
   (4379, false, 2280100, 701, 3249284094210),
   (4381, false, 165997, 7, 55457688),
   (4382, true, 46818, 1, 10085760),
   (4389, true, 112651, 5, 8561476),
   (4390, true, 34810, 1, 6442800),
   (4399, true, 1197782881, 45, 41452921305404)]

theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
theorem count : pts.length = 29 := rfl

end CongruentPoints24

#print axioms CongruentPoints24.on_curve
#print axioms CongruentPoints24.indep
#print axioms CongruentPoints24.count
