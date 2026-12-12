/-
  bsd/CongruentPoints12.lean — T39 goal G63: points for congruent curves in 1801–2000 with Tunnell A = 2B
  (n = 1806, 1807, 1830, 1839, 1846, 1855, 1858, 1869, 1870, 1878, 1885, 1886, 1887, 1903, 1910, 1918, 1919, 1927, 1939, 1943, 1958, 1965, 1974, 1981, 1983, 1991, 1995), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints12
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (1806, true, 183750, 1, 78762600),
   (1807, true, 28157934024025, 121818, 45590066824235463595),
   (1830, true, 37845, 1, 7353675),
   (1839, false, 777924, 97, 15245947710),
   (1846, false, 10021492, 217, 273345462468),
   (1855, true, 2770041820, 493, 143846537602950),
   (1858, true, 1726082, 23, 1864168560),
   (1869, true, 6069, 1, 449820),
   (1870, true, 17986, 3, 850816),
   (1878, true, 2178, 1, 51480),
   (1885, true, 6525, 1, 504600),
   (1886, true, 3362, 1, 161376),
   (1887, true, 1066479649, 305, 34353009421768),
   (1903, true, 2318228540329, 33945, 1145479275401959108),
   (1910, true, 5290, 1, 358800),
   (1918, true, 262766, 5, 132434064),
   (1919, true, 395890609, 310, 6970204801023),
   (1927, true, 3139718205625, 34799, 3722064023508721800),
   (1939, true, 76729, 6, 8823835),
   (1943, true, 232109077729, 2990, 111511224082859433),
   (1958, true, 9900, 1, 965580),
   (1965, true, 277440, 11, 75306600),
   (1974, true, 12138, 1, 1319472),
   (1981, true, 1792252, 27, 1420968934),
   (1983, true, 436921, 10, 257346469),
   (1991, true, 46627060489, 1350, 10037786776789987),
   (1995, true, 2205, 1, 44100)]

theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
theorem count : pts.length = 27 := rfl

end CongruentPoints12

#print axioms CongruentPoints12.on_curve
#print axioms CongruentPoints12.indep
#print axioms CongruentPoints12.count
