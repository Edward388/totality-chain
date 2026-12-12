/-
  bsd/CongruentPoints51.lean — T39 goal G105: points for congruent curves in 9401–9600 with Tunnell A = 2B
  (n = 9401, 9407, 9415, 9430, 9434, 9435, 9442, 9451, 9455, 9462, 9465, 9471, 9483, 9485, 9490, 9503, 9509, 9510, 9511, 9521, 9526, 9534, 9546, 9554, 9579, 9581, 9595), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints51
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (9401, true, 10201, 1, 399960),
   (9407, true, 47128225, 49, 283959905760),
   (9415, true, 2609339469025, 13741, 3085459719324009600),
   (9430, true, 284089, 4, 128298963),
   (9434, true, 23973129, 50, 21035981883),
   (9435, true, 116365, 1, 39564100),
   (9442, false, 6400, 1, 555360),
   (9451, true, 77077, 1, 21237216),
   (9455, true, 272415025, 22, 4495575535425),
   (9462, true, 98838, 1, 30930480),
   (9465, false, 49195815, 158, 1620971815275),
   (9471, true, 467313, 2, 318405087),
   (9483, true, 4134588, 17, 6294910230),
   (9485, true, 16231635, 17, 64455560400),
   (9490, true, 346385, 2, 202635225),
   (9503, true, 429777, 4, 263528985),
   (9509, true, 3368094846169, 13870, 5190081616407307947),
   (9510, true, 1320488265625, 11392, 539569196234408125),
   (9511, true, 59428681, 73, 239213661960),
   (9521, true, 152381710321, 3920, 16632645796264119),
   (9526, true, 8249516, 5, 23684360436),
   (9534, true, 927522, 7, 771698304),
   (9546, true, 68413, 1, 17718967),
   (9554, true, 1974025, 14, 877651515),
   (9579, false, 96123, 7, 142438176),
   (9581, false, 98397, 11, 362340732),
   (9595, true, 1723969, 10, 1880584953)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 27 := rfl

end CongruentPoints51

#print axioms CongruentPoints51.on_curve
#print axioms CongruentPoints51.indep
#print axioms CongruentPoints51.count
