/-
  lib/Chord.lean — T46 shared library, cycle 26: elliptic curve chord law (the sum point lies on the curve).

  curve E : y² = x³ + a x + b, K an integral domain (DetChain.NoZD). Without division, the slope λ is given by λ (x₂ − x₁) = y₂ − y₁.
    onE K a b x y           y·y = x³ + a x + b
    chord_on                P₁, P₂ ∈ E, x₁ ≠ x₂ ⇒ P₃ = (λ² − x₁ − x₂, λ(x₁ − x₃) − y₁) ∈ E
    tangent_on              P₁ ∈ E, λ·(2y₁) = 3x₁² + a ⇒ 2P₁ = (λ² − 2x₁, λ(x₁ − x₃) − y₁) ∈ E   (no zero-divisor condition)
  Proof: subtracting (x − x₁)(x − x₂)(x − x₃) from F(x) = x³ + a x + b − (λ(x − x₁) + y₁)² leaves a linear polynomial (x₃ was
  chosen so that the x², x³ terms cancel); it vanishes at x₁, x₂, so the linear polynomial is 0, hence F(x₃) = 0. Ring computations by lib_ring, combining hypotheses by lib_lc.

  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.LinComb
import lib.Vieta3

namespace LibChord
open DetChain LibRing

variable {R : Type} (K : CRing R)

def onE (a b x y : R) : Prop :=
  K.mul y y = K.add (K.add (K.mul (K.mul x x) x) (K.mul a x)) b

/-- The line L(x) = λ(x − x₁) + y₁. -/
def line (l x1 y1 x : R) : R := K.add (K.mul l (sub K x x1)) y1

/-- F(x) = x³ + a x + b − L(x)². -/
def F (a b l x1 y1 x : R) : R :=
  sub K (K.add (K.add (K.mul (K.mul x x) x) (K.mul a x)) b) (K.mul (line K l x1 y1 x) (line K l x1 y1 x))

/-- g(x) = F(x) − (x − x₁)(x − x₂)(x − x₃). -/
def g (a b l x1 y1 x2 x3 x : R) : R :=
  sub K (F K a b l x1 y1 x) (K.mul (K.mul (sub K x x1) (sub K x x2)) (sub K x x3))

/-- If x₃ = λ² − x₁ − x₂ then g is linear: g x = (g 1 − g 0) x + g 0. -/
theorem g_linear (a b l x1 y1 x2 x : R) :
    g K a b l x1 y1 x2 (sub K (sub K (K.mul l l) x1) x2) x
      = K.add (K.mul (sub K (g K a b l x1 y1 x2 (sub K (sub K (K.mul l l) x1) x2) K.one)
          (g K a b l x1 y1 x2 (sub K (sub K (K.mul l l) x1) x2) K.zero)) x)
        (g K a b l x1 y1 x2 (sub K (sub K (K.mul l l) x1) x2) K.zero) := by
  unfold g F line; lib_ring

/-- **Chord law: the third point is also on the curve.** -/
theorem chord_on (hK : NoZD K) (a b x1 y1 x2 y2 l : R)
    (h1 : onE K a b x1 y1) (h2 : onE K a b x2 y2) (hx : x1 ≠ x2)
    (hl : K.mul l (sub K x2 x1) = sub K y2 y1) :
    onE K a b (sub K (sub K (K.mul l l) x1) x2)
      (sub K (K.mul l (sub K x1 (sub K (sub K (K.mul l l) x1) x2))) y1) := by
  let x3 := sub K (sub K (K.mul l l) x1) x2
  let G := g K a b l x1 y1 x2 x3
  let α := sub K (G K.one) (G K.zero)
  let β := G K.zero
  have lin : ∀ x, G x = K.add (K.mul α x) β := fun x => g_linear K a b l x1 y1 x2 x
  -- F(x₁) = 0, F(x₂) = 0
  have F1 : F K a b l x1 y1 x1 = K.zero := by
    unfold F line onE at *
    lib_lc K [h1] [K.neg K.one]
  have F2 : F K a b l x1 y1 x2 = K.zero := by
    unfold F line onE at *
    lib_lc K [h2, hl] [K.neg K.one, K.neg (K.add (K.add y2 (K.mul l (sub K x2 x1))) y1)]
  -- g(x₁) = g(x₂) = 0
  have G1 : G x1 = K.zero := by
    show sub K (F K a b l x1 y1 x1) (K.mul (K.mul (sub K x1 x1) (sub K x1 x2)) (sub K x1 x3)) = K.zero
    rw [F1]; lib_ring
  have G2 : G x2 = K.zero := by
    show sub K (F K a b l x1 y1 x2) (K.mul (K.mul (sub K x2 x1) (sub K x2 x2)) (sub K x2 x3)) = K.zero
    rw [F2]; lib_ring
  rw [lin] at G1 G2
  -- α (x₁ − x₂) = 0 ⇒ α = 0 ⇒ β = 0
  have hα : K.mul (sub K x1 x2) α = K.zero := by
    have e : K.mul (sub K x1 x2) α = sub K (K.add (K.mul α x1) β) (K.add (K.mul α x2) β) := by lib_ring
    rw [e, G1, G2]; lib_ring
  have α0 : α = K.zero := LibVieta.cancel_left K hK _ _ (LibVieta.sub_ne_zero K _ _ hx) hα
  have β0 : β = K.zero := by
    have : β = K.add (K.mul α x1) β := by rw [α0]; lib_ring
    rw [this, G1]
  -- F(x₃) = 0
  have F3 : F K a b l x1 y1 x3 = K.zero := by
    have e : F K a b l x1 y1 x3 = K.add (G x3) (K.mul (K.mul (sub K x3 x1) (sub K x3 x2)) (sub K x3 x3)) := by
      show F K a b l x1 y1 x3 = K.add (sub K (F K a b l x1 y1 x3) (K.mul (K.mul (sub K x3 x1) (sub K x3 x2)) (sub K x3 x3)))
        (K.mul (K.mul (sub K x3 x1) (sub K x3 x2)) (sub K x3 x3))
      lib_ring
    rw [e, lin, α0, β0]; lib_ring
  -- y₃ = −L(x₃)
  show K.mul (sub K (K.mul l (sub K x1 x3)) y1) (sub K (K.mul l (sub K x1 x3)) y1)
    = K.add (K.add (K.mul (K.mul x3 x3) x3) (K.mul a x3)) b
  unfold F line at F3
  lib_lc K [F3] [K.neg K.one]

/-- **Tangent law: 2P is also on the curve.** λ·(2y₁) = 3x₁² + a, x₃ = λ² − 2x₁, y₃ = λ(x₁ − x₃) − y₁. -/
theorem tangent_on (a b x1 y1 l : R) (h1 : onE K a b x1 y1)
    (hl : K.mul l (K.mul (castZ K 2) y1) = K.add (K.mul (castZ K 3) (K.mul x1 x1)) a) :
    onE K a b (sub K (sub K (K.mul l l) x1) x1)
      (sub K (K.mul l (sub K x1 (sub K (sub K (K.mul l l) x1) x1))) y1) := by
  -- F(x₃) = F(x₁) + (x₃ − x₁)(3x₁² + a − 2λy₁) = 0
  have F3 : F K a b l x1 y1 (sub K (sub K (K.mul l l) x1) x1) = K.zero := by
    unfold F line
    unfold onE at h1
    lib_lc K [h1, hl] [K.neg K.one, K.neg (sub K (sub K (sub K (K.mul l l) x1) x1) x1)]
  unfold onE
  unfold F line at F3
  lib_lc K [F3] [K.neg K.one]

end LibChord

#print axioms LibChord.g_linear
#print axioms LibChord.chord_on
#print axioms LibChord.tangent_on
