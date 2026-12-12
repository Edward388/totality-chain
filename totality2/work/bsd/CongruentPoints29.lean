/-
  bsd/CongruentPoints29.lean — T39 goal G81: points for congruent curves in 5201–5400 with Tunnell A = 2B
  (n = 5206, 5207, 5213, 5214, 5215, 5226, 5245, 5246, 5259, 5270, 5273, 5278, 5302, 5306, 5311, 5314, 5327, 5334, 5335, 5343, 5358, 5359, 5362, 5365, 5367, 5394), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints29
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (5206, true, 16758, 1, 2062032),
   (5207, true, 2301289, 20, 1484704587),
   (5213, false, 1444, 5, 4952046),
   (5214, true, 74892, 1, 20445516),
   (5215, true, 22201, 2, 1132251),
   (5226, true, 53868, 1, 12443508),
   (5245, true, 1100401, 8, 1099300599),
   (5246, true, 112789, 3, 34400645),
   (5259, true, 3073009, 24, 906537655),
   (5270, true, 20421250, 47, 75820017000),
   (5273, true, 114169225, 119, 922806776760),
   (5278, true, 77077, 3, 16851835),
   (5302, false, 10082, 3, 4683160),
   (5306, true, 287282, 7, 65500296),
   (5311, true, 14145121, 17, 52885677600),
   (5314, false, 3136, 1, 240240),
   (5327, true, 18889716491218225, 366911, 2594328445039702293040560),
   (5334, false, 2480694, 97, 78949957680),
   (5335, true, 235225, 2, 113613675),
   (5343, true, 305279455441, 6825, 97679325555576136),
   (5358, true, 167884, 5, 41467348),
   (5359, false, 190463, 36, 3029916799),
   (5362, true, 8750, 1, 646800),
   (5365, false, 19044, 65, 3128062146),
   (5367, false, 476100, 13, 532695870),
   (5394, false, 1821606, 101, 74223733320)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
theorem count : pts.length = 26 := rfl

end CongruentPoints29

#print axioms CongruentPoints29.on_curve
#print axioms CongruentPoints29.indep
#print axioms CongruentPoints29.count
