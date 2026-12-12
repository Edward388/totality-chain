/-
  bsd/CongruentPoints131.lean — T39 goal G191: points for congruent curves in 25001–25200 with Tunnell A = 2B
  (n = 25014, 25018, 25021, 25023, 25027, 25045, 25049, 25070, 25071, 25085, 25095, 25105, 25109, 25121, 25122, 25134, 25149, 25151, 25174, 25177, 25194), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints131
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (25014, false, 4761698, 19, 16742525176),
   (25018, false, 6330807, 74, 344335155675),
   (25021, true, 234171539, 53, 3418235407860),
   (25023, false, 22123353, 31, 44328381300),
   (25027, true, 8514776524081, 8050, 24391334143734331521),
   (25045, true, 1225553132425801, 216932, 11761339335427448935749),
   (25049, true, 565213013575681, 52438, 13337342391998979769305),
   (25070, true, 297025, 2, 152373825),
   (25071, true, 20770118118585889, 69730, 2993304988507287603752713),
   (25085, true, 58725, 1, 12867300),
   (25095, false, 2824080, 11, 1874999700),
   (25105, true, 3358661002225, 9888, 4201418843419422025),
   (25109, false, 2178788, 39, 56280534526),
   (25121, true, 1099651921, 199, 15538822792080),
   (25122, true, 936150, 1, 905444280),
   (25134, false, 373451238, 149, 8012213049384),
   (25149, false, 5483189, 17, 11171115100),
   (25151, true, 5695866558031225, 215787, 420687817866836033373280),
   (25174, true, 3814025, 2, 7446014715),
   (25177, false, 134657, 3, 66874600),
   (25194, true, 229957, 3, 18363709)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 21 := rfl

end CongruentPoints131

#print axioms CongruentPoints131.on_curve
#print axioms CongruentPoints131.indep
#print axioms CongruentPoints131.count
