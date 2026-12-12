/-
  bsd/CongruentPoints460.lean — T39 goal G702: points for congruent curves in 90801–91000 with Tunnell A = 2B
  (n = 90809, 90829, 90861, 90865, 90870, 90902, 90915, 90935, 90943, 90973), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints460
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (90809, true, 6869641, 7, 13717789800),
   (90829, true, 378452584225, 1182, 219339902073328055),
   (90861, true, 13915900, 11, 31824562490),
   (90865, true, 167209855831225, 42798, 207969362376128677925),
   (90870, false, 248430, 11, 5478946200),
   (90902, true, 68888150, 7, 570567526320),
   (90915, true, 50094165, 23, 99186446700),
   (90935, true, 1399134025, 123, 9527084172100),
   (90943, true, 9941818894225, 2807, 31265672511089092560),
   (90973, true, 129313855140625, 37674, 80336639068873843375)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints460

#print axioms CongruentPoints460.on_curve
#print axioms CongruentPoints460.indep
#print axioms CongruentPoints460.count
