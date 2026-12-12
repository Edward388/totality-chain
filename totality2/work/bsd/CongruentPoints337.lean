/-
  bsd/CongruentPoints337.lean — T39 goal G437: points for congruent curves in 66201–66400 with Tunnell A = 2B
  (n = 66206, 66215, 66230, 66234, 66243, 66245, 66255, 66259, 66291, 66306, 66311, 66334, 66351, 66361, 66365, 66374, 66381), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints337
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (66206, false, 52094, 1, 9325680),
   (66215, true, 4891815945025, 7777, 6213176617149860100),
   (66230, true, 312650, 1, 170851200),
   (66234, true, 48898122, 19, 298263498624),
   (66243, true, 937443, 1, 905378760),
   (66245, false, 1295405, 9, 5926541500),
   (66255, true, 234050145, 23, 3540286701000),
   (66259, true, 664453729, 62, 15819327758295),
   (66291, true, 183027, 1, 72985536),
   (66306, true, 4276737, 8, 1099121409),
   (66311, true, 7194094916761, 9793, 9021406259557907160),
   (66334, true, 81634, 1, 13594560),
   (66351, true, 1692601, 1, 2200381300),
   (66361, false, 17689, 1, 8506680),
   (66365, true, 760562709459076225, 424126, 663206901483283840819883175),
   (66374, false, 15868314, 25, 152683038816),
   (66381, true, 1330672, 3, 1371590164)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 17 := rfl

end CongruentPoints337

#print axioms CongruentPoints337.on_curve
#print axioms CongruentPoints337.indep
#print axioms CongruentPoints337.count
