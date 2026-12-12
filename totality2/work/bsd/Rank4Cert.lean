/-
  bsd/Rank4Cert.lean — T39 cycle 501 (goal G152): rank ≥ 4 for the congruent curve n = 29274, from four points whose
  2-descent images, with the torsion images, span a group of order 64 in (Q*/Q*²)².

  Lean 4 core plus bsd/Rank2Cert (img, nontriv), bsd/Rank3Cert (mul2), rfl. Points (±a/b², c/b³) from the block search
  (box 6000): x = 485809/16, 30258, 35301, 34476. Checked:
    on_curve   the four points lie on y² = x³ − 29274²x
    indep      every one of the 15 nonzero products of δ(P₁), …, δ(P₄) avoids every torsion image, so E/2E has order
               ≥ 64 = 2^{r+2} and r ≥ 4 (DescentHomFull, TorsionShift, TorsionImage; tors = E[2] cited).
  With s₂(29274) = 4 (MonskyCheck147) and Monsky's bound (cited), the rank is exactly 4.
-/
import bsd.Rank3Cert

namespace Rank4Cert
open CongruentPoints5 DescentCert Rank2Cert Rank3Cert

def n : Nat := 29274
def pts : List (Bool × Nat × Nat × Nat) :=
  [(true, 485809, 4, 89874665), (true, 30258, 1, 1331352), (true, 35301, 1, 3706605), (true, 34476, 1, 3381300)]

theorem on_curve : pts.all (fun p => onC n p.1 p.2.1 p.2.2.1 p.2.2.2) = true := rfl

/-- all products of a nonempty subset of the images -/
def prods : List (Int × Int) → List (Int × Int)
  | [] => []
  | a :: as => let r := prods as; a :: r ++ r.map (mul2 a)

theorem nprods : (prods (pts.map (img n))).length = 15 := rfl

theorem indep : (prods (pts.map (img n))).all (nontriv n) = true := rfl

end Rank4Cert

#print axioms Rank4Cert.on_curve
#print axioms Rank4Cert.nprods
#print axioms Rank4Cert.indep
