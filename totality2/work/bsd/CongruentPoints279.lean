/-
  bsd/CongruentPoints279.lean — T39 goal G352: points for congruent curves in 54601–54800 with Tunnell A = 2B
  (n = 54607, 54629, 54634, 54641, 54646, 54670, 54671, 54678, 54685, 54722, 54723, 54735, 54745, 54786, 54791, 54795, 54797), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints279
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (54607, true, 32144874426025, 10953, 178425087309525662180),
   (54629, true, 563814174184116025, 3095638, 157192290137227441891833765),
   (54634, true, 24317676, 17, 91202269620),
   (54641, false, 48400, 1, 5578980),
   (54646, true, 48080025, 22, 278410753635),
   (54670, true, 70574, 1, 11856432),
   (54671, true, 525603250225, 2641, 262251234068336520),
   (54678, false, 55167918, 163, 10782457400520),
   (54685, true, 4093924989025, 2046, 8270462839456234025),
   (54722, true, 43480849188001, 16830, 267876850137362680751),
   (54723, false, 49284, 5, 303515514),
   (54735, true, 33930625, 13, 190159338500),
   (54745, true, 446075716321, 2842, 39321786462479319),
   (54786, false, 268203, 19, 10241620389),
   (54791, true, 2509208636, 61, 125275700108130),
   (54795, true, 1974025, 6, 104623325),
   (54797, true, 7065853, 7, 17373267120)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 17 := rfl

end CongruentPoints279

#print axioms CongruentPoints279.on_curve
#print axioms CongruentPoints279.indep
#print axioms CongruentPoints279.count
