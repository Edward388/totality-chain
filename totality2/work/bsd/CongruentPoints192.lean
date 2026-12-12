/-
  bsd/CongruentPoints192.lean — T39 goal G257: points for congruent curves in 37201–37400 with Tunnell A = 2B
  (n = 37201, 37214, 37230, 37238, 37241, 37271, 37285, 37310, 37329, 37334, 37351, 37373, 37381), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints192
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (37201, true, 231502584913681, 65040, 2583399313595773454329),
   (37214, true, 30106126, 21, 138488179600),
   (37230, true, 8153370, 11, 19405020600),
   (37238, false, 1058, 3, 10901080),
   (37241, true, 38809, 1, 2151240),
   (37271, true, 11239622311897225, 149298, 1188332527039033982791645),
   (37285, true, 7408222458025, 9594, 17869614614903235725),
   (37310, true, 4057690, 1, 8173347000),
   (37329, true, 7161372, 1, 19164100986),
   (37334, true, 3227158, 7, 4775924208),
   (37351, true, 9188943616, 415, 628999104431664),
   (37373, true, 357532, 3, 72479330),
   (37381, false, 751709, 33, 35288208620)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 13 := rfl

end CongruentPoints192

#print axioms CongruentPoints192.on_curve
#print axioms CongruentPoints192.indep
#print axioms CongruentPoints192.count
