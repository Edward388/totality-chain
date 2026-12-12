/-
  bsd/CongruentPoints755.lean — T39 goal G846: points for congruent curves in 149801–150000 with Tunnell A = 2B
  (n = 149807, 149819, 149838, 149843, 149870, 149910, 149929, 149934, 149937, 149951, 149977, 149995), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints755
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (149807, true, 1491446836266244225, 1194537, 1802621426936111945784100360),
   (149819, true, 1139025393, 76, 24996027645897),
   (149838, false, 78650, 1, 35767160),
   (149843, true, 8905450973477809, 243670, 36736374118227082040127),
   (149870, true, 6662742656640625, 52392, 542812892108547137584375),
   (149910, true, 526965, 1, 366730875),
   (149929, true, 23890087, 7, 111110566944),
   (149934, false, 2511654, 5, 4409594856),
   (149937, true, 141390591, 25, 1258941822264),
   (149951, true, 33051603601, 457, 1920964124461200),
   (149977, true, 314175625, 23, 5388278477400),
   (149995, true, 262205, 1, 110126100)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 12 := rfl

end CongruentPoints755

#print axioms CongruentPoints755.on_curve
#print axioms CongruentPoints755.indep
#print axioms CongruentPoints755.count
