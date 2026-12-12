/-
  bsd/CongruentPoints190.lean — T39 goal G254: points for congruent curves in 36801–37000 with Tunnell A = 2B
  (n = 36805, 36806, 36814, 36815, 36830, 36845, 36862, 36865, 36870, 36874, 36879, 36883, 36889, 36890, 36894, 36911, 36917, 36939, 36941, 36974, 36991), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints190
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (36805, true, 5723218905625, 6882, 13041275010314195125),
   (36806, false, 286286, 9, 1587786200),
   (36814, true, 6617522, 7, 16378596144),
   (36815, true, 4646467225, 351, 68761687780700),
   (36830, true, 6360408340225, 10632, 12127106002944529025),
   (36845, true, 127337515440630625, 764882, 44783805168221328682643625),
   (36862, false, 28322, 9, 502465600),
   (36865, true, 206236781689, 1573, 84000152733170088),
   (36870, true, 28253742930625, 26028, 70192177985886702625),
   (36874, true, 107234604, 23, 1091932288020),
   (36879, false, 179383332, 121, 6820948969002),
   (36883, true, 54208, 1, 9249240),
   (36889, true, 994009, 5, 369771348),
   (36890, true, 11212460, 17, 11627479500),
   (36894, true, 3517228, 9, 3478538492),
   (36911, true, 24952391825754121, 794044, 1421738143967157988073115),
   (36917, true, 8731507, 11, 22168836720),
   (36939, false, 34347, 1, 2519208),
   (36941, false, 3844, 5, 57258054),
   (36974, true, 59631962992, 559, 14285986808193576),
   (36991, true, 52647403759, 57, 12079926933884200)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 21 := rfl

end CongruentPoints190

#print axioms CongruentPoints190.on_curve
#print axioms CongruentPoints190.indep
#print axioms CongruentPoints190.count
