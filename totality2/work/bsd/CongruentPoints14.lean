/-
  bsd/CongruentPoints14.lean — T39 goal G65: points for congruent curves in 2201–2400 with Tunnell A = 2B
  (n = 2201, 2238, 2245, 2249, 2255, 2257, 2261, 2262, 2269, 2271, 2273, 2278, 2282, 2293, 2298, 2301, 2306, 2310, 2319, 2329, 2334, 2337, 2341, 2343, 2359, 2365, 2373, 2379, 2397), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints14
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (2201, true, 10001344, 55, 23601921672),
   (2238, true, 1669548, 11, 2128673700),
   (2245, false, 3034205, 321, 402913211500),
   (2249, true, 29929, 2, 4938285),
   (2255, true, 34225, 2, 6107775),
   (2257, false, 665856, 25, 1014763728),
   (2261, true, 269059, 9, 102242420),
   (2262, true, 528525, 13, 265331295),
   (2269, true, 41670962643025, 133518, 64649720618065593935),
   (2271, true, 8507261391841, 41314, 22087916797331296855),
   (2273, true, 3045025, 31, 3702024480),
   (2278, true, 1221025, 2, 1349195055),
   (2282, true, 6429698, 31, 15326061960),
   (2293, true, 1340882941225, 23562, 487774668279718835),
   (2298, true, 5202, 1, 336600),
   (2301, true, 1217307, 23, 15203916),
   (2306, true, 722402, 7, 606442656),
   (2310, true, 2541, 1, 53361),
   (2319, true, 44315895368801281, 2631565, 8694980275717856488253804),
   (2329, true, 469225, 9, 294297920),
   (2334, false, 773286, 25, 1087709688),
   (2337, true, 133209, 5, 43692552),
   (2341, true, 1933860871219225, 846198, 42406750832199577224245),
   (2343, false, 42811593, 293, 1285942230540),
   (2359, true, 113569, 5, 32707872),
   (2365, true, 2475, 1, 36300),
   (2373, true, 23548, 1, 3595130),
   (2379, true, 48841, 2, 10587005),
   (2397, true, 7823808, 31, 20914016760)]

theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
theorem count : pts.length = 29 := rfl

end CongruentPoints14

#print axioms CongruentPoints14.on_curve
#print axioms CongruentPoints14.indep
#print axioms CongruentPoints14.count
