/-
  bsd/CongruentPoints141.lean — T39 goal G201: points for congruent curves in 27001–27200 with Tunnell A = 2B
  (n = 27006, 27007, 27071, 27087, 27094, 27110, 27118, 27149, 27159, 27183, 27185, 27186), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints141
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (27006, true, 7442082, 1, 20301999696),
   (27007, true, 52030173808, 763, 11313309980234100),
   (27071, true, 52992, 1, 10486896),
   (27087, true, 39403268311579225, 1181953, 2180681717862758197368860),
   (27094, true, 50555358, 37, 244249674312),
   (27110, false, 3566615999, 1224, 2416237115550049),
   (27118, true, 31850, 1, 2981160),
   (27149, true, 56746827236401, 5526, 427431008243603893375),
   (27159, true, 987657, 1, 981171576),
   (27183, true, 26344865925625, 6111, 135120530341809197900),
   (27185, true, 40468966561, 1219, 489158242625484),
   (27186, true, 11409846, 19, 19657534680)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 12 := rfl

end CongruentPoints141

#print axioms CongruentPoints141.on_curve
#print axioms CongruentPoints141.indep
#print axioms CongruentPoints141.count
