/-
  bsd/CongruentPoints249.lean — T39 goal G320: points for congruent curves in 48601–48800 with Tunnell A = 2B
  (n = 48601, 48615, 48622, 48665, 48678, 48685, 48687, 48691, 48705, 48711, 48719, 48727, 48737, 48745, 48761, 48773, 48774, 48777, 48783, 48786, 48790), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints249
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (48601, true, 78652, 1, 17342766),
   (48615, true, 55815, 1, 6478200),
   (48622, false, 22453767, 58, 767718803565),
   (48665, true, 5628139820202907225, 2971676, 13313048798261616009712503075),
   (48678, true, 74725, 1, 15497965),
   (48685, true, 53235, 1, 4968600),
   (48687, true, 164612775625, 1591, 44276385513672100),
   (48691, false, 2116, 1, 2237670),
   (48705, true, 3480975, 7, 4727937600),
   (48711, true, 60840039, 1, 474552304200),
   (48719, true, 3956848, 9, 575983828),
   (48727, true, 46854025, 31, 10962240120),
   (48737, true, 4801913025530569, 127585, 328179876446561778309372),
   (48745, true, 8841375168025, 4428, 26135288056630051075),
   (48761, true, 616000084783801, 105160, 7391312838811876154451),
   (48773, false, 18391951, 20, 27907124343),
   (48774, true, 6553452, 11, 7293992076),
   (48777, true, 63900, 1, 10434870),
   (48783, false, 11956343, 139, 3258834777800),
   (48786, false, 7185407, 16, 27382483457),
   (48790, false, 319672199, 438, 167254589062099)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 21 := rfl

end CongruentPoints249

#print axioms CongruentPoints249.on_curve
#print axioms CongruentPoints249.indep
#print axioms CongruentPoints249.count
