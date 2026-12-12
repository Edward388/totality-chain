/-
  bsd/CongruentPoints171.lean — T39 goal G234: points for congruent curves in 33001–33200 with Tunnell A = 2B
  (n = 33005, 33011, 33014, 33015, 33019, 33022, 33031, 33037, 33051, 33054, 33065, 33077, 33078, 33110, 33113, 33117, 33122, 33126, 33155, 33166, 33169, 33170, 33182, 33189, 33197), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints171
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (33005, false, 4205, 1, 2122800),
   (33011, false, 3920400, 37, 89142948180),
   (33014, true, 32056594, 27, 119891661560),
   (33015, true, 34225, 1, 1668700),
   (33019, true, 38637, 1, 3943836),
   (33022, false, 65276199, 130, 4477917880701),
   (33031, true, 160743880467361, 49038, 1771787349159076398025),
   (33037, true, 12953277189376225, 175602, 1469678023746542530929385),
   (33051, true, 35643, 1, 2519208),
   (33054, false, 1839362, 9, 2638584928),
   (33065, true, 151321, 2, 28599669),
   (33077, false, 13475, 1, 3506580),
   (33078, true, 33525, 1, 999045),
   (33110, true, 1251614, 5, 1050300888),
   (33113, true, 3896007348180025, 342848, 10664251148368305618195),
   (33117, true, 53067, 1, 9552060),
   (33122, false, 32400, 1, 1238040),
   (33126, true, 2288614411486225, 252926, 41349410117370569052505),
   (33155, true, 616225, 2, 472401225),
   (33166, true, 211968, 1, 96388032),
   (33169, true, 75872151601, 623, 20595864100098960),
   (33170, true, 57245, 1, 11162775),
   (33182, true, 18536048, 17, 68294415960),
   (33189, true, 11560107, 11, 36856683396),
   (33197, true, 4998663021361, 7300, 10452556021401769641)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 25 := rfl

end CongruentPoints171

#print axioms CongruentPoints171.on_curve
#print axioms CongruentPoints171.indep
#print axioms CongruentPoints171.count
