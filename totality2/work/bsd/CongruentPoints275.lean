/-
  bsd/CongruentPoints275.lean — T39 goal G347: points for congruent curves in 53801–54000 with Tunnell A = 2B
  (n = 53805, 53815, 53833, 53846, 53859, 53862, 53878, 53890, 53905, 53909, 53935, 53941, 53945, 53970, 53985, 53995, 53999), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints275
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (53805, true, 18667275, 7, 79844717700),
   (53815, true, 1311025, 3, 1394930600),
   (53833, true, 23520768193, 652, 833274097803615),
   (53846, true, 73081137350, 1013, 12930185284507920),
   (53859, true, 99940009, 18, 983752135795),
   (53862, true, 35645184, 5, 212662633248),
   (53878, false, 3584151, 10, 7615748757),
   (53890, true, 2512225, 6, 2529810575),
   (53905, true, 532784309858641, 98978, 1629221288127719381361),
   (53909, true, 54332, 1, 1577226),
   (53935, false, 13540100, 59, 689054054850),
   (53941, true, 130891, 1, 43146720),
   (53945, true, 1382978352001, 4830, 674396819669371751),
   (53970, true, 1387029, 5, 378658917),
   (53985, true, 55815, 1, 3348900),
   (53995, true, 1357205, 1, 1579880400),
   (53999, false, 1258884, 5, 546960414)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 17 := rfl

end CongruentPoints275

#print axioms CongruentPoints275.on_curve
#print axioms CongruentPoints275.indep
#print axioms CongruentPoints275.count
