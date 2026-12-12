/-
  bsd/CongruentPoints18.lean — T39 goal G70: points for congruent curves in 3001–3200 with Tunnell A = 2B
  (n = 3001, 3003, 3005, 3007, 3014, 3017, 3018, 3021, 3026, 3029, 3030, 3045, 3053, 3055, 3063, 3070, 3081, 3085, 3090, 3093, 3094, 3099, 3102, 3111, 3122, 3129, 3135, 3145, 3157, 3161, 3165, 3171, 3173, 3183, 3190, 3191, 3198, 3199), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints18
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (3001, false, 1990921, 89, 33422921400),
   (3003, true, 7203, 1, 555660),
   (3005, true, 16002605, 41, 60742632600),
   (3007, true, 2697775, 23, 3578840880),
   (3014, true, 18769, 2, 1970745),
   (3017, true, 1300327, 9, 1456366240),
   (3018, true, 7350, 1, 574560),
   (3021, true, 172197, 7, 36505764),
   (3026, true, 5202, 1, 305184),
   (3029, true, 54289, 4, 5700345),
   (3030, false, 404496, 125, 30109525992),
   (3045, true, 108045, 1, 35500500),
   (3053, true, 169771267, 119, 2139128217120),
   (3055, true, 14885220025, 1533, 1590863988591800),
   (3063, true, 821306699085601, 85230, 23528737198788762787849),
   (3070, false, 204020, 27, 1006677100),
   (3081, true, 243399, 5, 113910732),
   (3085, false, 12996, 13, 59417142),
   (3090, true, 63654, 1, 16040808),
   (3093, true, 4107, 1, 173160),
   (3094, true, 184093, 1, 78975897),
   (3099, true, 1067089, 8, 1083095335),
   (3102, true, 48598, 1, 10691560),
   (3111, true, 80879378449, 4325, 15974244699855832),
   (3122, true, 3150, 1, 23520),
   (3129, true, 3751969, 33, 3041981020),
   (3135, true, 5415, 1, 324900),
   (3145, true, 34225, 3, 3559400),
   (3157, true, 54695025, 74, 383765819745),
   (3161, false, 30276, 25, 343718382),
   (3165, false, 45466215, 122, 83124436725),
   (3171, false, 15987, 7, 19541808),
   (3173, true, 17328475, 31, 71008497840),
   (3183, true, 23668284025, 2623, 1381196829253780),
   (3190, true, 593021, 7, 440523369),
   (3191, true, 6925734841, 343, 575519182951560),
   (3198, true, 63897600, 23, 510592642560),
   (3199, false, 2547216, 29, 1381920540)]

theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
theorem count : pts.length = 38 := rfl

end CongruentPoints18

#print axioms CongruentPoints18.on_curve
#print axioms CongruentPoints18.indep
#print axioms CongruentPoints18.count
