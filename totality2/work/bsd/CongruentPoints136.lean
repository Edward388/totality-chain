/-
  bsd/CongruentPoints136.lean — T39 goal G196: points for congruent curves in 26001–26200 with Tunnell A = 2B
  (n = 26013, 26045, 26059, 26063, 26067, 26070, 26078, 26089, 26093, 26115, 26123, 26130), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints136
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (26013, true, 105625, 2, 5902325),
   (26045, false, 3600, 1, 1547700),
   (26059, true, 217948, 1, 101018898),
   (26063, true, 18431049121, 770, 1363813718228919),
   (26067, true, 141267, 1, 52184160),
   (26070, true, 172480, 1, 70809200),
   (26078, true, 2412982, 9, 1811930120),
   (26089, true, 1576804681, 223, 35585965290840),
   (26093, false, 250185892, 113, 3480407447550),
   (26115, false, 21564015, 38, 143658155025),
   (26123, true, 488153404, 135, 2382740023958),
   (26130, true, 516906, 1, 371160504)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 12 := rfl

end CongruentPoints136

#print axioms CongruentPoints136.on_curve
#print axioms CongruentPoints136.indep
#print axioms CongruentPoints136.count
