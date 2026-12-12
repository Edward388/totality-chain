/-
  bsd/CongruentPoints83.lean — T39 goal G137: points for congruent curves in 15401–15600 with Tunnell A = 2B
  (n = 15405, 15423, 15429, 15449, 15465, 15470, 15477, 15481, 15485, 15499, 15509, 15510, 15515, 15542, 15546, 15549, 15551, 15558, 15567, 15569, 15585, 15589), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints83
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (15405, true, 167164, 3, 38182438),
   (15423, false, 1521, 5, 15037308),
   (15429, true, 1243338121, 282, 7089134310755),
   (15449, true, 4481689, 17, 823851720),
   (15465, true, 17340, 1, 1032750),
   (15470, true, 31850, 1, 4968600),
   (15477, true, 52974537, 34, 362912163075),
   (15481, false, 8281, 1, 1190280),
   (15485, true, 504811, 5, 230193816),
   (15499, true, 856251, 7, 365947560),
   (15509, true, 1423249, 8, 1216877895),
   (15510, true, 2672890, 13, 855324800),
   (15515, true, 18125, 1, 1261500),
   (15542, false, 28322, 3, 23052680),
   (15546, true, 16428, 1, 680652),
   (15549, true, 254113, 4, 26096113),
   (15551, true, 700616907550561, 80017, 18356518975650065364960),
   (15558, true, 18150, 1, 1259280),
   (15567, false, 74529, 5, 104278356),
   (15569, true, 121198081, 7, 1334243241120),
   (15585, false, 735, 2, 1689975),
   (15589, false, 468452, 33, 11614841218)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 22 := rfl

end CongruentPoints83

#print axioms CongruentPoints83.on_curve
#print axioms CongruentPoints83.indep
#print axioms CongruentPoints83.count
