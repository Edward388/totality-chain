/-
  lang/AutForm2 — moderate growth of functions on GL_n(A_F) (second part of rung L4e of the LGL statement).
  The height of g ∈ GL_n(A_F) is ‖g‖ = Π_v max_(i,j) max(|g_ij|_v, |(g⁻¹)_ij|_v). With the coordinates of AdeleQ
  (a real Cauchy sequence and a finite adele x/D, x ∈ Ẑ, per coordinate) it is bounded by H as soon as
      every real coordinate of g and of an inverse h is at most H in absolute value, and
      every finite coordinate is written with a denominator D ≤ H        (|x/D|_fin ≤ D for x ∈ Ẑ);
  a bound read off a non-reduced representation is only larger, so quantifying over all H that bound some
  representation gives the usual condition |φ(g)| ≤ C ‖g‖^M.
    ratLe, absLe              x ≤ y and |x| ≤ y in ℚ (LibGron.le over LibRat)
    RealAbsLe x q             the real x satisfies |x| ≤ q (eventually within every e > 0)
    RealLe x q                x ≤ q for a real x
    absSq z                   |z|² as a real (Cauchy sequence of x_k² + y_k²)
    HtBound F n g H           g has an inverse h in GL_n(A_F) with all real coordinates of g, h bounded by H and all
                              finite denominators ≤ H
    ModGrowth F n φ           there are rationals C and M with |φ(g)|² ≤ C · H^(2M) whenever HtBound g H
  Lean 4 core plus lang/AutForm; definitions, no axioms.
-/
import lang.AutForm

namespace AutForm2

open DetChain LibRing LibCS LibGron LibCauchy LibCReal LibCxReal NumField AdeleQ LevelK AutForm

/-- x ≤ y in ℚ. -/
def ratLe (x y : LibRat.Q) : Prop := LibGron.le LibRat.ratR LibRat.ratPos x y

/-- |x| ≤ y in ℚ. -/
def absLe (x y : LibRat.Q) : Prop := ratLe x y ∧ ratLe (LibRat.ratR.neg x) y

/-- the real x (a Cauchy sequence) satisfies |x| ≤ q: for every e > 0, eventually |x_k| ≤ q + e. -/
def RealAbsLe (x : Nat → LibRat.Q) (q : LibRat.Q) : Prop :=
  ∀ e, PosE LibRat.ratR LibRat.ratPos e → Exists fun K0 : Nat => ∀ k, K0 ≤ k → absLe (x k) (LibRat.ratR.add q e)

/-- the real x satisfies x ≤ q. -/
def RealLe (x : Nat → LibRat.Q) (q : LibRat.Q) : Prop :=
  ∀ e, PosE LibRat.ratR LibRat.ratPos e → Exists fun K0 : Nat => ∀ k, K0 ≤ k → ratLe (x k) (LibRat.ratR.add q e)

/-- |z|² as a sequence of rationals x_k² + y_k². -/
def absSq (z : Cq) : Nat → LibRat.Q := fun k =>
  LibRat.ratR.add (LibRat.ratR.mul (z.1.1 k) (z.1.1 k)) (LibRat.ratR.mul (z.2.1 k) (z.2.1 k))

/-- the natural number H as a rational. -/
def natQ (H : Nat) : LibRat.Q := LibRat.normQ (Int.ofNat H) 1 (Nat.succ_pos 0)

/-- every coordinate of the matrix A (n × n over A_F) has real part bounded by H and finite denominator ≤ H. -/
def CoordBound (F : NF) (n : Nat) (A : MatA) (H : Nat) : Prop :=
  ∀ i j t : Nat, i < n → j < n → t < degZ F.f →
    RealAbsLe (coord (entA F A i j) t).1 (natQ H) ∧ (coord (entA F A i j) t).2.1 + 1 ≤ H

/-- **height bound** ‖g‖ ≤ H, witnessed by an inverse h. -/
def HtBound (F : NF) (n : Nat) (g : MatA) (H : Nat) : Prop :=
  Exists fun h : MatA => MatAEq F n (mmA F n g h) (idA F n) ∧ MatAEq F n (mmA F n h g) (idA F n) ∧
    CoordBound F n g H ∧ CoordBound F n h H

/-- **moderate growth**: |φ(g)|² ≤ C · H^(2M) whenever ‖g‖ ≤ H. -/
def ModGrowth (F : NF) (n : Nat) (φ : MatA → Cq) : Prop :=
  Exists fun C : LibRat.Q => Exists fun M : Nat => ∀ g : MatA, ∀ H : Nat, InGL F n g → HtBound F n g H →
    RealLe (absSq (φ g)) (LibRat.ratR.mul C (natQ (H ^ (2 * M))))

end AutForm2

#print axioms AutForm2.ratLe
#print axioms AutForm2.absLe
#print axioms AutForm2.RealAbsLe
#print axioms AutForm2.RealLe
#print axioms AutForm2.absSq
#print axioms AutForm2.natQ
#print axioms AutForm2.CoordBound
#print axioms AutForm2.HtBound
#print axioms AutForm2.ModGrowth
