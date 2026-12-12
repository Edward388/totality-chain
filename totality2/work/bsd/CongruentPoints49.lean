/-
  bsd/CongruentPoints49.lean — T39 goal G103: points for congruent curves in 9001–9200 with Tunnell A = 2B
  (n = 9006, 9015, 9021, 9022, 9030, 9049, 9055, 9061, 9066, 9070, 9086, 9089, 9102, 9111, 9118, 9121, 9131, 9165, 9170, 9173, 9174, 9191), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints49
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (9006, true, 725020525, 101, 19364690040065),
   (9015, true, 361201, 4, 199021751),
   (9021, true, 35491900, 43, 186638202890),
   (9022, false, 406250, 9, 387179000),
   (9030, true, 129430, 3, 36240400),
   (9049, true, 1287323092111225, 201312, 44274425509464844860595),
   (9055, true, 34869025, 62, 12234067575),
   (9061, false, 8100, 1, 365490),
   (9066, true, 13122, 1, 1086696),
   (9070, false, 2420, 3, 4013900),
   (9086, true, 4174604, 5, 8516851308),
   (9089, true, 555025, 2, 412605585),
   (9102, true, 1119546, 5, 1159849656),
   (9111, true, 8306575344769, 29714, 5968426468195046375),
   (9118, true, 18818, 1, 2258160),
   (9121, false, 4626783, 92, 165758689551),
   (9131, true, 23092092, 49, 34852903674),
   (9165, true, 22054656, 49, 6934810896),
   (9170, true, 12005, 1, 848925),
   (9173, true, 372843852997225, 26042, 7198301271065321761965),
   (9174, true, 9900, 1, 370260),
   (9191, true, 93592553041, 1845, 26985517520594464)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 22 := rfl

end CongruentPoints49

#print axioms CongruentPoints49.on_curve
#print axioms CongruentPoints49.indep
#print axioms CongruentPoints49.count
