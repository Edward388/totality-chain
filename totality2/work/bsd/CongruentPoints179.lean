/-
  bsd/CongruentPoints179.lean — T39 goal G242: points for congruent curves in 34601–34800 with Tunnell A = 2B
  (n = 34601, 34609, 34611, 34615, 34621, 34639, 34671, 34685, 34689, 34697, 34698, 34706, 34710, 34751, 34765, 34782, 34795), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints179
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (34601, false, 22743, 1, 3932544),
   (34609, true, 33988841329, 315, 6234138889792892),
   (34611, false, 447564432, 143, 11599253920548),
   (34615, true, 297689, 2, 143783787),
   (34621, false, 842724, 5, 181173726),
   (34639, true, 36848, 1, 2412228),
   (34671, true, 62943232, 41, 188592138944),
   (34685, true, 34372835, 19, 187675679100),
   (34689, true, 23571904, 25, 44915533208),
   (34697, false, 16900, 1, 3939390),
   (34698, true, 124002, 1, 41921640),
   (34706, true, 366892, 1, 221235876),
   (34710, true, 28594810, 13, 149656205600),
   (34751, false, 14973775, 28, 88075981545),
   (34765, false, 156523165, 71, 986158225800),
   (34782, true, 278850, 1, 146100240),
   (34795, true, 174636357150025, 37178, 2218580357664022292925)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 17 := rfl

end CongruentPoints179

#print axioms CongruentPoints179.on_curve
#print axioms CongruentPoints179.indep
#print axioms CongruentPoints179.count
