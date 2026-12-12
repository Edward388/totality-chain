/-
  bsd/CongruentPoints239.lean — T39 goal G309: points for congruent curves in 46601–46800 with Tunnell A = 2B
  (n = 46605, 46614, 46655, 46657, 46658, 46661, 46662, 46670, 46685, 46686, 46690, 46718, 46726, 46735, 46739, 46743, 46745, 46754, 46774, 46793), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints239
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (46605, false, 1194375, 22, 24617194875),
   (46614, true, 119481051414, 65, 41299801425251712),
   (46655, true, 74431, 1, 15821904),
   (46657, false, 1138489, 5, 270753384),
   (46658, true, 26548402, 13, 130618137840),
   (46661, true, 152897305477225, 20618, 1874623113821169459795),
   (46662, true, 1285326, 5, 611815176),
   (46670, true, 3350906, 5, 5750154696),
   (46685, true, 6122185233025, 2354, 15134623734660795225),
   (46686, true, 1134018, 1, 1206595152),
   (46690, true, 117740, 1, 37088100),
   (46718, false, 13218750, 17, 9993516000),
   (46726, false, 538996, 23, 18142777380),
   (46735, true, 3460380625, 268, 49456230198375),
   (46739, true, 195398973, 41, 2500857607248),
   (46743, true, 15790627860385225, 130037, 1981774988804973254122340),
   (46745, true, 437019025, 2, 9135881881425),
   (46754, false, 1354896, 25, 33976952808),
   (46774, true, 42073213, 29, 96810463113),
   (46793, true, 29994313, 4, 164218863675)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 20 := rfl

end CongruentPoints239

#print axioms CongruentPoints239.on_curve
#print axioms CongruentPoints239.indep
#print axioms CongruentPoints239.count
