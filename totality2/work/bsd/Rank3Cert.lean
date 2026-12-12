/-
  bsd/Rank3Cert.lean — T39 cycle 410 (goal G127): rank ≥ 3 for the congruent curve n = 1254 (analytic rank 3,
  a2_cong7), from three points whose 2-descent images, with the torsion images, span a group of order 32.

  Lean 4 core plus bsd/CongruentPoints5 (onC), bsd/Rank2Cert (img, nontriv), rfl. Points (±a/b², c/b³) from the C
  search (box 3000): x = −98, 4332, 9196. Checked:
    on_curve   the three points lie on y² = x³ − 1254²x
    indep      each of the 7 nonzero products of δ(P₁), δ(P₂), δ(P₃) avoids every torsion image — so the images
               with the torsion images span order 2⁵ in (Q*/Q*²)², E/2E has order ≥ 32 = 2^{r+2} and r ≥ 3
               (DescentHomFull, TorsionShift, TorsionImage; tors = E[2] cited), as in Rank2Cert.
-/
import bsd.Rank2Cert

namespace Rank3Cert
open CongruentPoints5 DescentCert Rank2Cert

def n : Nat := 1254
def P₁ : Bool × Nat × Nat × Nat := (false, 98, 1, 12376)
def P₂ : Bool × Nat × Nat × Nat := (true, 4332, 1, 272916)
def P₃ : Bool × Nat × Nat × Nat := (true, 9196, 1, 873620)

theorem on_curve : [P₁, P₂, P₃].all (fun p => onC n p.1 p.2.1 p.2.2.1 p.2.2.2) = true := rfl

def mul2 (a b : Int × Int) : Int × Int := (a.1 * b.1, a.2 * b.2)

theorem indep :
    let a := img n P₁; let b := img n P₂; let c := img n P₃
    [a, b, c, mul2 a b, mul2 a c, mul2 b c, mul2 (mul2 a b) c].all (nontriv n) = true := rfl

end Rank3Cert

#print axioms Rank3Cert.on_curve
#print axioms Rank3Cert.indep
