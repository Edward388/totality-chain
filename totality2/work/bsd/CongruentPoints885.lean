/-
  bsd/CongruentPoints885.lean — T39 goal G873: points for congruent curves in 175801–176000 with Tunnell A = 2B
  (n = 175802, 175814, 175827, 175835, 175849, 175858, 175882, 175885, 175890, 175895, 175921, 175935, 175945, 175985, 175987, 175994), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints885
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (175802, false, 13834678, 19, 230379314880),
   (175814, false, 7197218, 9, 32966809624),
   (175827, true, 222163548, 1, 3311380354050),
   (175835, true, 26121491, 7, 126033464964),
   (175849, true, 11215801, 7, 24044882280),
   (175858, true, 48328750, 7, 330592413600),
   (175882, true, 962500798, 69, 14723007607000),
   (175885, true, 762529958463025, 44034, 18833111023602214654975),
   (175890, false, 156816, 1, 31546152),
   (175895, true, 119428483520, 697, 28833462968442600),
   (175921, false, 6125087, 98, 4181413464663),
   (175935, true, 16226938225, 163, 1979447109582700),
   (175945, false, 121495, 1, 44358600),
   (175985, true, 4543434025, 123, 248156692292600),
   (175987, true, 142725457, 6, 1703428329295),
   (175994, true, 192556, 1, 34283340)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 16 := rfl

end CongruentPoints885

#print axioms CongruentPoints885.on_curve
#print axioms CongruentPoints885.indep
#print axioms CongruentPoints885.count
