/-
  bsd/CongruentPoints35.lean — T39 goal G89: points for congruent curves in 6201–6400 with Tunnell A = 2B
  (n = 6205, 6206, 6213, 6215, 6222, 6230, 6242, 6245, 6251, 6270, 6274, 6279, 6285, 6286, 6290, 6302, 6305, 6335, 6342, 6346, 6351, 6355, 6365, 6386, 6391), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints35
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (6205, true, 13304410199115025, 505362, 1523668970714818571183825),
   (6206, true, 664042, 3, 539202104),
   (6213, true, 8968323, 11, 26763052680),
   (6215, true, 319225, 6, 128647675),
   (6222, true, 212194, 5, 66483872),
   (6230, false, 4821620, 103, 144743903100),
   (6242, true, 1566304813441, 15720, 340368273578973761),
   (6245, true, 654631370635225, 35278, 16748063906296490464725),
   (6251, true, 3895612, 9, 7623665686),
   (6270, true, 9900, 1, 762300),
   (6274, true, 1344571045202449, 178568, 48754470389814964519815),
   (6279, true, 34983, 1, 6436872),
   (6285, true, 69360, 1, 18191700),
   (6286, false, 414736, 25, 2515977912),
   (6290, true, 855625, 2, 791110875),
   (6302, true, 6498, 1, 127680),
   (6305, true, 9409, 1, 677448),
   (6335, true, 52693153590025, 87837, 142919389820216531600),
   (6342, true, 6703494, 25, 13996895472),
   (6346, true, 6498, 1, 112632),
   (6351, true, 260300978809, 6095, 56103121439090252),
   (6355, true, 8405, 1, 504300),
   (6365, true, 72618475, 81, 506266291700),
   (6386, false, 19375, 16, 227540775),
   (6391, false, 136739097, 683, 34825655911068)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 25 := rfl

end CongruentPoints35

#print axioms CongruentPoints35.on_curve
#print axioms CongruentPoints35.indep
#print axioms CongruentPoints35.count
