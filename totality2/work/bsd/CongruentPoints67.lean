/-
  bsd/CongruentPoints67.lean — T39 goal G121: points for congruent curves in 12601–12800 with Tunnell A = 2B
  (n = 12603, 12606, 12614, 12621, 12629, 12630, 12638, 12669, 12670, 12673, 12682, 12694, 12706, 12710, 12719, 12747, 12751, 12761, 12765, 12773, 12785), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints67
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (12603, true, 365403, 1, 220749480),
   (12606, true, 802582, 7, 459076904),
   (12614, true, 12325786, 7, 43219049280),
   (12621, false, 10443, 1, 724284),
   (12629, true, 1161120467809, 864, 1251127602237161105),
   (12630, true, 2613645, 11, 3427833375),
   (12638, true, 1338649, 10, 510643107),
   (12669, true, 1533052, 11, 22003066),
   (12670, true, 42950490025, 166, 8900980216286325),
   (12673, true, 13248, 1, 444360),
   (12682, true, 2339897, 2, 3578434125),
   (12694, false, 114242, 3, 323128),
   (12706, false, 3650402, 17, 760407648),
   (12710, true, 133209, 2, 44938173),
   (12719, true, 668656, 7, 198089340),
   (12747, true, 638428, 1, 510013070),
   (12751, true, 137569441, 103, 293442690240),
   (12761, true, 43687, 1, 8732976),
   (12765, true, 15032064, 31, 33684036912),
   (12773, true, 126847352598409, 49200, 1385547873641871080923),
   (12785, true, 22242844385, 1238, 1569774577202775)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 21 := rfl

end CongruentPoints67

#print axioms CongruentPoints67.on_curve
#print axioms CongruentPoints67.indep
#print axioms CongruentPoints67.count
