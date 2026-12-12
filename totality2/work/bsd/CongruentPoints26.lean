/-
  bsd/CongruentPoints26.lean — T39 goal G78: points for congruent curves in 4601–4800 with Tunnell A = 2B
  (n = 4607, 4614, 4615, 4633, 4634, 4641, 4646, 4647, 4649, 4669, 4674, 4681, 4685, 4686, 4695, 4705, 4711, 4718, 4726, 4731, 4747, 4763, 4774, 4790, 4791, 4793, 4794), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints26
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (4607, true, 134657, 1, 49384320),
   (4614, true, 591361, 10, 284444641),
   (4615, true, 2146225, 9, 3096160300),
   (4633, true, 7225, 1, 471240),
   (4634, true, 219122, 1, 102549096),
   (4641, true, 48841, 1, 10745020),
   (4646, false, 336743, 18, 851383709),
   (4647, true, 4580644259728849, 585450, 290674716665207205778993),
   (4649, true, 55071241, 97, 248292114840),
   (4669, true, 21025, 2, 1400265),
   (4674, true, 6498, 1, 363888),
   (4681, true, 11881, 1, 1190280),
   (4685, false, 2669956, 29, 4734542778),
   (4686, true, 110902, 3, 34157816),
   (4695, true, 2449225, 21, 2047552100),
   (4705, true, 18361225, 38, 73093594275),
   (4711, false, 2266327, 23, 1560443808),
   (4718, true, 9946048, 31, 27918439920),
   (4726, false, 98, 3, 421064),
   (4731, false, 14881275, 271, 1339099652520),
   (4747, false, 36978143, 216, 1327883656015),
   (4763, false, 69696, 5, 25488408),
   (4774, true, 15523326, 55, 22433962824),
   (4790, true, 24010, 1, 3645600),
   (4791, true, 289647399721, 938, 155868535366149005),
   (4793, true, 1153173270144025, 256496, 37667419266139552468605),
   (4794, true, 5202, 1, 145656)]

theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
theorem count : pts.length = 27 := rfl

end CongruentPoints26

#print axioms CongruentPoints26.on_curve
#print axioms CongruentPoints26.indep
#print axioms CongruentPoints26.count
