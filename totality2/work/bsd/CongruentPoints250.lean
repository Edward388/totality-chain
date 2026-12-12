/-
  bsd/CongruentPoints250.lean — T39 goal G321: points for congruent curves in 48801–49000 with Tunnell A = 2B
  (n = 48805, 48815, 48831, 48837, 48846, 48865, 48887, 48893, 48895, 48899, 48913, 48919, 48923, 48927, 48930, 48934, 48974, 48977, 48982, 48989, 48990, 48994, 48995), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints250
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (48805, false, 31205, 3, 77396300),
   (48815, true, 39716079260, 151, 7911866347906950),
   (48831, true, 56535359856, 115, 13441629056873004),
   (48837, true, 11864614695025, 11488, 34311869883137563145),
   (48846, true, 7909942138, 261, 638220297611512),
   (48865, true, 5951805865, 12, 459169287879275),
   (48887, true, 279775, 1, 145706820),
   (48893, false, 2007837, 47, 153014141280),
   (48895, false, 13259455, 17, 17787653400),
   (48899, true, 1391260353289, 2592, 1594607492089007515),
   (48913, true, 6757662025, 363, 166962637551680),
   (48919, true, 25772128369, 93, 4136822586999440),
   (48923, true, 58725, 1, 7871760),
   (48927, false, 2729807, 28, 63216156905),
   (48930, false, 623294, 23, 20429202304),
   (48934, true, 1068722, 1, 1103675496),
   (48974, false, 336844206, 863, 669396116429040),
   (48977, true, 2088025, 4, 2796651555),
   (48982, false, 1244918, 7, 2289548640),
   (48989, true, 583298671586929, 97030, 8624209834758106872033),
   (48990, true, 2318860, 3, 3466695700),
   (48994, false, 3080162, 33, 93483001088),
   (48995, true, 319225, 2, 142371525)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 23 := rfl

end CongruentPoints250

#print axioms CongruentPoints250.on_curve
#print axioms CongruentPoints250.indep
#print axioms CongruentPoints250.count
