/-
  bsd/CongruentPoints339.lean — T39 goal G443: points for congruent curves in 66601–66800 with Tunnell A = 2B
  (n = 66613, 66633, 66659, 66669, 66703, 66711, 66722, 66729, 66742, 66757, 66766, 66769, 66774, 66794), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints339
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (66613, true, 43889363819473225, 164346, 9186999820042160423413315),
   (66633, true, 95817, 1, 21313440),
   (66659, true, 213660360429405409, 447570, 98568042932033826579165673),
   (66669, true, 293907, 1, 155182896),
   (66703, true, 7363123556736025, 181427, 603076796898276352348320),
   (66711, true, 5874966411889, 9118, 4696697970483507935),
   (66722, false, 1922, 1, 2923920),
   (66729, true, 720447, 1, 608880636),
   (66742, false, 12942644, 15, 27397651996),
   (66757, true, 1613227225, 138, 39887844188885),
   (66766, false, 28322, 3, 101012912),
   (66769, true, 10864518289, 287, 976630972817760),
   (66774, false, 10374708, 97, 2023389924444),
   (66794, true, 8133853, 9, 17321723783)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 14 := rfl

end CongruentPoints339

#print axioms CongruentPoints339.on_curve
#print axioms CongruentPoints339.indep
#print axioms CongruentPoints339.count
