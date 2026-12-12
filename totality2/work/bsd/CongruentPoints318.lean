/-
  bsd/CongruentPoints318.lean — T39 goal G394: points for congruent curves in 62401–62600 with Tunnell A = 2B
  (n = 62402, 62403, 62437, 62454, 62457, 62471, 62486, 62489, 62491, 62509, 62510, 62521, 62526, 62553, 62566, 62567, 62569, 62590), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints318
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (62402, false, 5333378, 17, 39785366880),
   (62403, true, 10727643, 13, 6436585800),
   (62437, false, 13456, 5, 181060572),
   (62454, true, 112000938, 41, 412918446528),
   (62457, true, 690060361, 70, 16246972981891),
   (62471, true, 20296827900, 391, 2551497748587390),
   (62486, false, 4183975, 26, 85977137085),
   (62489, false, 45927, 1, 9081072),
   (62491, true, 567853, 3, 59056712),
   (62509, true, 3286102443121, 5310, 5027602914285980831),
   (62510, true, 351310, 1, 204903600),
   (62521, false, 4078903, 41, 212098692624),
   (62526, false, 74792571, 65, 2191156572717),
   (62553, true, 54434247, 1, 401613259320),
   (62566, false, 1122498, 7, 3022532136),
   (62567, true, 1938075392, 157, 51673109254800),
   (62569, true, 3292413879001, 3060, 5878743602933742749),
   (62590, false, 62410, 1, 1185000)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 18 := rfl

end CongruentPoints318

#print axioms CongruentPoints318.on_curve
#print axioms CongruentPoints318.indep
#print axioms CongruentPoints318.count
