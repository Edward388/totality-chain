/-
  bsd/CongruentPoints1201.lean — T39 goal G905: points for congruent curves in 239001–239200 with Tunnell A = 2B
  (n = 239042, 239046, 239054, 239057, 239070, 239083, 239105, 239115, 239118, 239127, 239134, 239154, 239163, 239190), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1201
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (239042, true, 397150, 1, 199870320),
   (239046, true, 3119046, 1, 5492289600),
   (239054, false, 21386846583, 1864, 121427538185335131),
   (239057, false, 17364100, 11, 96401187870),
   (239070, true, 566743163432018521, 611010, 421333545046633855168164931),
   (239083, true, 2300641225, 98, 6889423948035),
   (239105, false, 2187441, 5, 8227694748),
   (239115, true, 2360085, 1, 3607039800),
   (239118, false, 43552278, 23, 783742279320),
   (239127, true, 1805577, 1, 2404814040),
   (239134, false, 1315452992, 143, 170820432298992),
   (239154, false, 88519686, 971, 2121465667590360),
   (239163, true, 12703318681, 230, 128913587811829),
   (239190, true, 364140, 1, 165683700)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 14 := rfl

end CongruentPoints1201

#print axioms CongruentPoints1201.on_curve
#print axioms CongruentPoints1201.indep
#print axioms CongruentPoints1201.count
