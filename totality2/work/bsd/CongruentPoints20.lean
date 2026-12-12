/-
  bsd/CongruentPoints20.lean — T39 goal G72: points for congruent curves in 3401–3600 with Tunnell A = 2B
  (n = 3406, 3409, 3414, 3415, 3433, 3434, 3435, 3439, 3443, 3445, 3458, 3471, 3477, 3478, 3485, 3486, 3495, 3502, 3503, 3526, 3533, 3534, 3542, 3543, 3554, 3567, 3570, 3590, 3593, 3594, 3595), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints20
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (3406, true, 4015674, 11, 8004576840),
   (3409, false, 63, 44, 52384479),
   (3414, false, 21218, 11, 60093496),
   (3415, true, 5269343205025, 15639, 11942884105310006900),
   (3433, true, 1542679036964209, 381965, 57309268004435561094552),
   (3434, true, 243049, 8, 51166005),
   (3435, true, 52441, 2, 11589461),
   (3439, true, 32761, 1, 5896980),
   (3443, true, 2449225, 12, 3753682235),
   (3445, false, 777924, 41, 5061407274),
   (3458, false, 448574, 15, 425779424),
   (3471, true, 7921, 1, 633680),
   (3477, true, 10807103613, 737, 1106188276641300),
   (3478, true, 9265392, 19, 27942878040),
   (3485, false, 81796, 5, 8580858),
   (3486, true, 124002, 1, 43648704),
   (3495, true, 13757214720, 661, 1603628351841600),
   (3502, true, 180625, 2, 76534425),
   (3503, true, 923977609, 315, 26023083992648),
   (3526, true, 485809, 10, 232931127),
   (3533, false, 3407716, 85, 46699068702),
   (3534, true, 5766, 1, 345960),
   (3542, true, 7169008, 1, 19195018920),
   (3543, false, 729, 5, 2391444),
   (3554, true, 2134178, 17, 2732970912),
   (3567, true, 151869987025, 4433, 52503146958151720),
   (3570, true, 6069, 1, 382347),
   (3590, true, 3610, 1, 22800),
   (3593, false, 2025, 1, 133560),
   (3594, true, 6498, 1, 436392),
   (3595, false, 1680907679, 1092, 161683936062319)]

theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
theorem count : pts.length = 31 := rfl

end CongruentPoints20

#print axioms CongruentPoints20.on_curve
#print axioms CongruentPoints20.indep
#print axioms CongruentPoints20.count
