/-
  bsd/CongruentPoints13.lean — T39 goal G64: points for congruent curves in 2001–2200 with Tunnell A = 2B
  (n = 2005, 2006, 2014, 2015, 2021, 2022, 2030, 2031, 2035, 2038, 2046, 2047, 2054, 2055, 2059, 2085, 2086, 2093, 2094, 2111, 2113, 2119, 2130, 2134, 2135, 2139, 2145, 2154, 2159, 2170, 2189, 2190, 2191, 2195, 2199), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints13
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (2005, true, 779805625, 158, 21731168398875),
   (2006, true, 118354, 3, 40240360),
   (2014, false, 131323478, 293, 1288816101144),
   (2015, true, 83265625, 201, 159596067500),
   (2021, false, 9059283, 79, 26414658684),
   (2022, true, 2028, 1, 7020),
   (2030, true, 2205, 1, 40425),
   (2031, true, 458329, 15, 23833108),
   (2035, true, 34225, 4, 1950825),
   (2038, false, 7380482, 219, 264784877000),
   (2046, true, 2178, 1, 34848),
   (2047, true, 4225, 1, 240240),
   (2054, true, 49729914, 103, 315232279440),
   (2055, true, 2667619201, 1139, 4807714936024),
   (2059, true, 867941, 7, 803121360),
   (2085, true, 1159260, 7, 1243306350),
   (2086, false, 219303, 22, 461516349),
   (2093, true, 4994588, 29, 10446030750),
   (2094, true, 1461612, 13, 1714470876),
   (2111, true, 8837692081, 2023, 175038613571760),
   (2113, true, 14938225, 71, 40479907440),
   (2119, true, 238918849, 335, 356217755868),
   (2130, true, 2205, 1, 26775),
   (2134, true, 2178, 1, 20328),
   (2135, true, 66422175625, 5151, 8938870324397000),
   (2139, true, 2883, 1, 103788),
   (2145, true, 4225, 1, 236600),
   (2154, true, 2178, 1, 15048),
   (2159, true, 347633, 8, 188079177),
   (2170, true, 2205, 1, 18375),
   (2189, true, 435611, 1, 287503260),
   (2190, true, 799350, 19, 105514200),
   (2191, true, 83923921, 113, 724849833840),
   (2195, true, 2645, 1, 75900),
   (2199, true, 537289, 6, 389534525)]

theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
theorem count : pts.length = 35 := rfl

end CongruentPoints13

#print axioms CongruentPoints13.on_curve
#print axioms CongruentPoints13.indep
#print axioms CongruentPoints13.count
