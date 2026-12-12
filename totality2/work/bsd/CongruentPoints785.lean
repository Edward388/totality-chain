/-
  bsd/CongruentPoints785.lean — T39 goal G851: points for congruent curves in 155801–156000 with Tunnell A = 2B
  (n = 155805, 155806, 155811, 155814, 155838, 155846, 155855, 155870, 155899, 155930, 155946, 155955, 155958, 155971, 155985, 155986, 155991), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints785
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (155805, false, 1310309, 3, 571635064),
   (155806, false, 32798, 1, 27584544),
   (155811, true, 98927856, 23, 544142673900),
   (155814, true, 212268, 1, 66414348),
   (155838, true, 1507650, 1, 1841273280),
   (155846, false, 19604, 1, 21647340),
   (155855, true, 6359867432995729, 170699, 355077079990624389437292),
   (155870, true, 1544530, 3, 803155600),
   (155899, false, 515871, 140, 2194673662383),
   (155930, false, 19220, 1569, 53217229057300),
   (155946, false, 13254, 5, 448833456),
   (155955, true, 1974025, 2, 2631375325),
   (155958, true, 637593, 2, 105202845),
   (155971, true, 20181361631063095681, 8582040, 74541496520607242606116788671),
   (155985, false, 125889135, 31, 913066030800),
   (155986, true, 673486, 1, 537675600),
   (155991, true, 111628823881, 171, 37265045528505340)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 17 := rfl

end CongruentPoints785

#print axioms CongruentPoints785.on_curve
#print axioms CongruentPoints785.indep
#print axioms CongruentPoints785.count
