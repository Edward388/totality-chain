/-
  bsd/CongruentPoints469.lean — T39 goal G711: points for congruent curves in 92601–92800 with Tunnell A = 2B
  (n = 92630, 92631, 92666, 92685, 92690, 92721, 92742, 92749, 92753, 92758, 92773, 92774, 92783, 92785, 92786), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints469
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (92630, true, 801191680, 93, 211396952800),
   (92631, true, 1159543, 3, 867839588),
   (92666, false, 170617783, 58, 3407779322661),
   (92685, true, 49530864, 19, 257028036012),
   (92690, true, 894010, 3, 303963400),
   (92721, true, 994009, 2, 919458325),
   (92742, true, 283134192, 1, 4764183221160),
   (92749, true, 2023494130060225, 71238, 88526582820769748194745),
   (92753, true, 4332930625, 89, 281085150376800),
   (92758, false, 1814139, 5, 1945526109),
   (92773, true, 76166633, 14, 645512214675),
   (92774, false, 30976, 1, 15391200),
   (92783, true, 1969040400625, 4191, 1550704014663961400),
   (92785, true, 35722225, 12, 198008293175),
   (92786, false, 850, 1, 2705040)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 15 := rfl

end CongruentPoints469

#print axioms CongruentPoints469.on_curve
#print axioms CongruentPoints469.indep
#print axioms CongruentPoints469.count
