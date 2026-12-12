/-
  bsd/CongruentPoints1087.lean — T39 goal G894: points for congruent curves in 216201–216400 with Tunnell A = 2B
  (n = 216206, 216213, 216223, 216226, 216230, 216258, 216338, 216339, 216354), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1087
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (216206, false, 126324949783, 1798, 244331865904959189),
   (216213, true, 60691057, 8, 460357012745),
   (216223, true, 669375, 1, 518292600),
   (216226, true, 1145102894318161, 39556, 37019675665357555682265),
   (216230, true, 35505488041, 110, 6672074319171339),
   (216258, true, 17786850, 1, 75009533040),
   (216338, true, 307845620761, 1170, 46642780691051741),
   (216339, true, 642333322849, 1722, 26110917036454825),
   (216354, true, 414469897, 42, 3290895840709)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 9 := rfl

end CongruentPoints1087

#print axioms CongruentPoints1087.on_curve
#print axioms CongruentPoints1087.indep
#print axioms CongruentPoints1087.count
