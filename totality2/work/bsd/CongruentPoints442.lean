/-
  bsd/CongruentPoints442.lean — T39 goal G666: points for congruent curves in 87201–87400 with Tunnell A = 2B
  (n = 87209, 87230, 87243, 87245, 87261, 87265, 87274, 87286, 87287, 87289, 87295, 87349, 87365, 87371), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints442
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (87209, true, 12185105174089, 6386, 40682702025892146435),
   (87230, true, 115328125, 9, 1236192945625),
   (87243, true, 104142025, 34, 264986795645),
   (87245, true, 3826251953457025, 207718, 42404582213043211572825),
   (87261, true, 11164275, 11, 12119936940),
   (87265, true, 1785013912830625, 68133, 73448095388778858623500),
   (87274, true, 87362, 1, 1158696),
   (87286, true, 257695323769, 1552, 75642072143548365),
   (87287, true, 1977367503721, 305, 2780528988964253856),
   (87289, true, 143007946539649, 14579, 1695720797123023087800),
   (87295, true, 294911929, 23, 5002048333308),
   (87349, true, 261131540989225, 26562, 4100571902260084061645),
   (87365, true, 1124340012404490025, 1433378, 1176901910153436018923352525),
   (87371, true, 272420471677225, 25616, 4395646900161779448405)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 14 := rfl

end CongruentPoints442

#print axioms CongruentPoints442.on_curve
#print axioms CongruentPoints442.indep
#print axioms CongruentPoints442.count
