/-
  bsd/CongruentPoints54.lean — T39 goal G108: points for congruent curves in 10001–10200 with Tunnell A = 2B
  (n = 10001, 10005, 10010, 10011, 10030, 10031, 10033, 10038, 10047, 10059, 10069, 10070, 10074, 10101, 10127, 10135, 10145, 10146, 10149, 10166, 10195, 10199), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints54
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (10001, true, 1370137, 3, 1600320016),
   (10005, true, 23805, 1, 3332700),
   (10010, true, 59290, 1, 14229600),
   (10011, true, 368064, 1, 223215480),
   (10030, true, 42627500, 23, 276149470500),
   (10031, true, 3073009, 17, 1787218560),
   (10033, false, 1166744047, 1103, 415027155750480),
   (10038, true, 1199541, 5, 1284708411),
   (10047, true, 874892717449, 1635, 817951337148181168),
   (10059, true, 1217307, 11, 22312836),
   (10069, true, 431321252087775625, 256878, 283270122666506622522664675),
   (10070, true, 13680, 1, 1083000),
   (10074, true, 95922, 1, 29543976),
   (10101, true, 24843, 1, 3577392),
   (10127, true, 2411684288, 241, 114858762234840),
   (10135, true, 10503143740, 1009, 201082635315150),
   (10145, false, 900, 1, 303150),
   (10146, true, 526338, 7, 125385408),
   (10149, false, 11492, 7, 53296802),
   (10166, true, 11466, 1, 567840),
   (10195, true, 18605, 1, 2122800),
   (10199, true, 24649, 1, 3523080)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 22 := rfl

end CongruentPoints54

#print axioms CongruentPoints54.on_curve
#print axioms CongruentPoints54.indep
#print axioms CongruentPoints54.count
