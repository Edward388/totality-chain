/-
  bsd/CongruentPoints15.lean — T39 goal G67: points for congruent curves in 2401–2600 with Tunnell A = 2B
  (n = 2405, 2406, 2415, 2418, 2431, 2434, 2445, 2454, 2465, 2469, 2470, 2478, 2479, 2485, 2486, 2494, 2501, 2530, 2533, 2542, 2559, 2566, 2567, 2569, 2581, 2590, 2594, 2598), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints15
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (2405, false, 196, 1, 33558),
   (2406, false, 108578, 17, 226310104),
   (2415, true, 126960, 1, 45229500),
   (2418, true, 11532, 1, 1210860),
   (2431, true, 231361, 5, 107376516),
   (2434, true, 2962178, 31, 3128059968),
   (2445, false, 198005, 9, 1771100),
   (2454, true, 5046, 1, 313200),
   (2465, true, 21025, 1, 3027600),
   (2469, true, 2031987, 23, 2218929804),
   (2470, true, 5850, 1, 405600),
   (2478, true, 563922, 7, 413542800),
   (2479, true, 358383253206169, 247506, 6145340659648066272565),
   (2485, true, 176435, 1, 74102700),
   (2486, true, 3564, 1, 152460),
   (2494, true, 482589, 13, 163275945),
   (2501, false, 100, 1, 24990),
   (2530, true, 2645, 1, 39675),
   (2533, true, 151119565081, 4750, 54383334228971979),
   (2542, true, 30258, 1, 5244720),
   (2559, true, 1460958107401, 18306, 1429650708234264035),
   (2566, false, 18818, 33, 383319944),
   (2567, true, 474113, 8, 306228735),
   (2569, true, 3703, 1, 162288),
   (2581, false, 900, 1, 72570),
   (2590, true, 24010, 3, 891800),
   (2594, true, 1682209, 6, 2178460655),
   (2598, true, 3750, 1, 165600)]

theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
theorem count : pts.length = 28 := rfl

end CongruentPoints15

#print axioms CongruentPoints15.on_curve
#print axioms CongruentPoints15.indep
#print axioms CongruentPoints15.count
