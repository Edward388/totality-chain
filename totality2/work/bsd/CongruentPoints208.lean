/-
  bsd/CongruentPoints208.lean — T39 goal G274: points for congruent curves in 40401–40600 with Tunnell A = 2B
  (n = 40405, 40406, 40417, 40430, 40439, 40467, 40470, 40477, 40495, 40502, 40505, 40506, 40514, 40547, 40549, 40565, 40577, 40586, 40593), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints208
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (40405, true, 969682473075625, 100978, 27334698252694049845875),
   (40406, false, 15842, 11, 615366648),
   (40417, true, 86218286206545025, 550392, 25059670222322041509540545),
   (40430, true, 2886130, 7, 3565629600),
   (40439, true, 83167, 1, 20958084),
   (40467, true, 189525, 1, 80605980),
   (40470, true, 92271600, 47, 219468000600),
   (40477, true, 66337108784567569, 1040270, 12831393823749991729996497),
   (40495, true, 24675697225, 414, 3719688486982525),
   (40502, false, 65456468, 47, 493464385260),
   (40505, false, 900, 1, 1214850),
   (40506, true, 62694, 1, 11981520),
   (40514, false, 1872326686, 215, 1742399044512),
   (40547, true, 454597, 1, 305284980),
   (40549, true, 154652, 1, 58690434),
   (40565, true, 45619, 1, 4457628),
   (40577, true, 17551985084049025, 294008, 2278451992793102580168255),
   (40586, true, 18101356, 11, 74125052820),
   (40593, true, 6559168, 1, 16798279960)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 19 := rfl

end CongruentPoints208

#print axioms CongruentPoints208.on_curve
#print axioms CongruentPoints208.indep
#print axioms CongruentPoints208.count
