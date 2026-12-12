/-
  bsd/CongruentPoints771.lean — T39 goal G848: points for congruent curves in 153001–153200 with Tunnell A = 2B
  (n = 153010, 153011, 153049, 153053, 153066, 153069, 153085, 153095, 153142, 153169, 153183, 153195), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints771
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (153010, true, 204490, 1, 61347000),
   (153011, true, 7693533, 7, 4786064088),
   (153049, false, 1825201, 5, 4543186032),
   (153053, true, 3120825042279025, 62582, 171096619632458785931745),
   (153066, true, 206082, 1, 62641224),
   (153069, true, 153328, 1, 3488212),
   (153085, true, 742077228250512025, 609546, 637373787597448036777038475),
   (153095, false, 40401, 1, 29681268),
   (153142, true, 2540623801969201, 69570, 122488205221789505873801),
   (153169, false, 461041, 17, 30054875760),
   (153183, false, 152100, 1, 7091370),
   (153195, true, 44702301, 17, 41304926124)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 12 := rfl

end CongruentPoints771

#print axioms CongruentPoints771.on_curve
#print axioms CongruentPoints771.indep
#print axioms CongruentPoints771.count
