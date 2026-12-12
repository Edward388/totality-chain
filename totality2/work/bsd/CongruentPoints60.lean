/-
  bsd/CongruentPoints60.lean — T39 goal G114: points for congruent curves in 11201–11400 with Tunnell A = 2B
  (n = 11201, 11207, 11211, 11215, 11226, 11234, 11237, 11238, 11239, 11245, 11265, 11278, 11297, 11303, 11310, 11326, 11330, 11334, 11369, 11377, 11390, 11391), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints60
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (11201, false, 8303, 71, 5145066696),
   (11207, true, 322741225, 151, 3541698714840),
   (11211, true, 377437, 3, 223442704),
   (11215, true, 39722677660, 361, 7911586921705350),
   (11226, false, 7078039775, 1888, 3313469794707505),
   (11234, false, 10082, 1, 497568),
   (11237, true, 38502025, 52, 146727841755),
   (11238, true, 263538, 1, 135166680),
   (11239, true, 162400134121, 2681, 56774086267014600),
   (11245, false, 443556, 13, 1230712722),
   (11265, true, 33840060, 11, 196695348750),
   (11278, false, 146168519, 1650, 371211977639629),
   (11297, true, 238975, 3, 105722540),
   (11303, true, 9517225, 7, 29310881160),
   (11310, true, 44109, 1, 8954127),
   (11326, false, 98, 9, 9081856),
   (11330, true, 53045, 1, 11935125),
   (11334, false, 7001282, 97, 281564230472),
   (11369, true, 46824199321, 553, 10104272488227240),
   (11377, true, 1221025, 7, 1200401280),
   (11390, true, 381565, 3, 227031175),
   (11391, true, 1200457918140625, 278931, 28055231558128922036500)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 22 := rfl

end CongruentPoints60

#print axioms CongruentPoints60.on_curve
#print axioms CongruentPoints60.indep
#print axioms CongruentPoints60.count
