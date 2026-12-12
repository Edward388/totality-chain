/-
  bsd/CongruentPoints713.lean — T39 goal G842: points for congruent curves in 141401–141600 with Tunnell A = 2B
  (n = 141410, 141465, 141491, 141510, 141513, 141526, 141558, 141585, 141595), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints713
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (141410, false, 188796491, 885, 1521818964228277),
   (141465, true, 168540, 1, 37611450),
   (141491, false, 665783363, 71, 6602023999536),
   (141510, true, 11173771110, 103, 1170425881684800),
   (141513, true, 158025, 1, 27956880),
   (141526, true, 348524, 1, 188026740),
   (141558, false, 9216, 5, 339738048),
   (141585, false, 21636015, 17, 161544828600),
   (141595, true, 1166410800025, 982, 1251068225763912075)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 9 := rfl

end CongruentPoints713

#print axioms CongruentPoints713.on_curve
#print axioms CongruentPoints713.indep
#print axioms CongruentPoints713.count
