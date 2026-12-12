/-
  bsd/CongruentPoints999.lean — T39 goal G885: points for congruent curves in 198601–198800 with Tunnell A = 2B
  (n = 198645, 198679, 198686, 198690, 198699, 198723, 198730, 198731, 198762, 198771, 198785, 198790), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints999
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (198645, true, 460275, 1, 281688300),
   (198679, true, 385378982521, 243, 239128152554008900),
   (198686, true, 285442, 1, 109493616),
   (198690, true, 14002650, 7, 37660368600),
   (198699, true, 1149483, 1, 1213854048),
   (198723, false, 8700627, 7, 12896750880),
   (198730, true, 1952230, 3, 1093248800),
   (198731, true, 296413, 1, 119735148),
   (198762, false, 8947587, 7, 11505783465),
   (198771, true, 6079419, 5, 8635274928),
   (198785, false, 514089135, 58, 9696457808625),
   (198790, false, 8801186, 9, 40002148088)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 12 := rfl

end CongruentPoints999

#print axioms CongruentPoints999.on_curve
#print axioms CongruentPoints999.indep
#print axioms CongruentPoints999.count
