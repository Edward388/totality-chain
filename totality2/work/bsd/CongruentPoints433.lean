/-
  bsd/CongruentPoints433.lean — T39 goal G654: points for congruent curves in 85401–85600 with Tunnell A = 2B
  (n = 85405, 85415, 85443, 85463, 85467, 85470, 85539, 85553, 85559, 85561, 85585), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints433
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (85405, true, 1701150025, 118, 50172710603325),
   (85415, true, 2411809, 3, 3550182848),
   (85443, true, 128079057, 32, 1058573406105),
   (85463, true, 126554505025, 551, 44064750410451420),
   (85467, false, 20667, 1, 11922120),
   (85470, true, 89100, 1, 7514100),
   (85539, false, 1076403, 7, 4202737344),
   (85553, true, 1225561814400625, 65826, 40894685036566816858975),
   (85559, true, 5149400254441, 7018, 6715805750196092205),
   (85561, false, 76313, 1, 10688376),
   (85585, true, 214466510065, 622, 98129721378077025)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 11 := rfl

end CongruentPoints433

#print axioms CongruentPoints433.on_curve
#print axioms CongruentPoints433.indep
#print axioms CongruentPoints433.count
