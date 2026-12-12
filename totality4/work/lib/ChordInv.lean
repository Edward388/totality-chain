/-
  lib/ChordInv.lean — T46 shared library, cycle 685 (G528, G529): chord law using inverse witnesses (no integral-domain hypothesis).

  Curve y² = x³ + A x² + a x + b (LibChordA.onE), any commutative ring:
    chord_inv   P₁, P₂ on the curve, w(x₂ − x₁) = 1, λ = (y₂ − y₁)w ⇒ P₁ + P₂ = (λ² − A − x₁ − x₂, λ(x₁ − x₃) − y₁) on the curve
    add_T       T = (t, 0) on the curve, w(x − t) = 1 ⇒ P + T = (λ² − A − x − t, λ(x − x₃) − y), λ = y w, is on the curve
    chord_symm  with the same λ, (P₁, P₂) and (P₂, P₁) give the same third point
    neg_on      (x, y) on the curve ⇒ (x, −y) on the curve
  Lean 4 core only, no axioms.
-/
import lib.ChordA

namespace LibChordInv
open DetChain LibRing LibChordA

variable {R : Type} (K : CRing R)

/-- **Chord law (inverse-witness version).** -/
theorem chord_inv (A a b x1 y1 x2 y2 w : R)
    (h1 : onE K A a b x1 y1) (h2 : onE K A a b x2 y2) (hw : K.mul w (sub K x2 x1) = K.one) :
    onE K A a b (sub K (sub K (sub K (K.mul (K.mul (sub K y2 y1) w) (K.mul (sub K y2 y1) w)) A) x1) x2)
      (sub K (K.mul (K.mul (sub K y2 y1) w) (sub K x1 (sub K (sub K (sub K (K.mul (K.mul (sub K y2 y1) w) (K.mul (sub K y2 y1) w)) A) x1) x2))) y1) := by
  let l := K.mul (sub K y2 y1) w
  have hl : K.mul l (sub K x2 x1) = sub K y2 y1 := by
    show K.mul (K.mul (sub K y2 y1) w) (sub K x2 x1) = _
    have : K.mul (K.mul (sub K y2 y1) w) (sub K x2 x1) = K.mul (sub K y2 y1) (K.mul w (sub K x2 x1)) := by lib_ring
    rw [this, hw]; lib_ring
  show onE K A a b (sub K (sub K (sub K (K.mul l l) A) x1) x2) (sub K (K.mul l (sub K x1 (sub K (sub K (sub K (K.mul l l) A) x1) x2))) y1)
  let x3 := sub K (sub K (sub K (K.mul l l) A) x1) x2
  let G := g K A a b l x1 y1 x2 x3
  let α := sub K (G K.one) (G K.zero)
  let β := G K.zero
  have lin : ∀ x, G x = K.add (K.mul α x) β := fun x => g_linear K A a b l x1 y1 x2 x
  have F1 : F K A a b l x1 y1 x1 = K.zero := by
    unfold F line onE at *
    lib_lc K [h1] [K.neg K.one]
  have F2 : F K A a b l x1 y1 x2 = K.zero := by
    unfold F line onE at *
    lib_lc K [h2, hl] [K.neg K.one, K.neg (K.add (K.add y2 (K.mul l (sub K x2 x1))) y1)]
  have G1 : G x1 = K.zero := by
    show sub K (F K A a b l x1 y1 x1) (K.mul (K.mul (sub K x1 x1) (sub K x1 x2)) (sub K x1 x3)) = K.zero
    rw [F1]; lib_ring
  have G2 : G x2 = K.zero := by
    show sub K (F K A a b l x1 y1 x2) (K.mul (K.mul (sub K x2 x1) (sub K x2 x2)) (sub K x2 x3)) = K.zero
    rw [F2]; lib_ring
  rw [lin] at G1 G2
  have hα : K.mul (sub K x2 x1) α = K.zero := by
    have e : K.mul (sub K x2 x1) α = sub K (K.add (K.mul α x2) β) (K.add (K.mul α x1) β) := by lib_ring
    rw [e, G1, G2]; lib_ring
  have α0 : α = K.zero := by
    have e : α = K.mul w (K.mul (sub K x2 x1) α) := by
      have : K.mul w (K.mul (sub K x2 x1) α) = K.mul (K.mul w (sub K x2 x1)) α := by lib_ring
      rw [this, hw]; lib_ring
    rw [e, hα]; lib_ring
  have β0 : β = K.zero := by
    have : β = K.add (K.mul α x1) β := by rw [α0]; lib_ring
    rw [this, G1]
  have F3 : F K A a b l x1 y1 x3 = K.zero := by
    have e : F K A a b l x1 y1 x3 = K.add (G x3) (K.mul (K.mul (sub K x3 x1) (sub K x3 x2)) (sub K x3 x3)) := by
      show F K A a b l x1 y1 x3 = K.add (sub K (F K A a b l x1 y1 x3) (K.mul (K.mul (sub K x3 x1) (sub K x3 x2)) (sub K x3 x3)))
        (K.mul (K.mul (sub K x3 x1) (sub K x3 x2)) (sub K x3 x3))
      lib_ring
    rw [e, lin, α0, β0]; lib_ring
  show K.mul (sub K (K.mul l (sub K x1 x3)) y1) (sub K (K.mul l (sub K x1 x3)) y1)
    = K.add (K.add (K.add (K.mul (K.mul x3 x3) x3) (K.mul A (K.mul x3 x3))) (K.mul a x3)) b
  unfold F line at F3
  lib_lc K [F3] [K.neg K.one]

/-- **Adding a 2-torsion point.** -/
theorem add_T (A a b x y t w : R) (hP : onE K A a b x y) (hT : onE K A a b t K.zero) (hw : K.mul w (sub K x t) = K.one) :
    onE K A a b (sub K (sub K (sub K (K.mul (K.mul y w) (K.mul y w)) A) x) t)
      (sub K (K.mul (K.mul y w) (sub K x (sub K (sub K (sub K (K.mul (K.mul y w) (K.mul y w)) A) x) t))) y) := by
  have hw' : K.mul (K.neg w) (sub K t x) = K.one := by rw [← hw]; lib_ring
  have e := chord_inv K A a b x y t K.zero (K.neg w) hP hT hw'
  have hl : K.mul (sub K K.zero y) (K.neg w) = K.mul y w := by lib_ring
  rw [hl] at e; exact e

/-- **Symmetry of the secant formula.** -/
theorem chord_symm (x1 y1 x2 y2 l A : R) (hl : K.mul l (sub K x2 x1) = sub K y2 y1) :
    sub K (sub K (sub K (K.mul l l) A) x1) x2 = sub K (sub K (sub K (K.mul l l) A) x2) x1 ∧
    sub K (K.mul l (sub K x1 (sub K (sub K (sub K (K.mul l l) A) x1) x2))) y1
      = sub K (K.mul l (sub K x2 (sub K (sub K (sub K (K.mul l l) A) x2) x1))) y2 := by
  refine ⟨by lib_ring, ?_⟩
  lib_lc K [hl] [K.neg K.one]

theorem neg_on (A a b x y : R) (h : onE K A a b x y) : onE K A a b x (K.neg y) := by
  unfold onE at *; rw [← h]; lib_ring

end LibChordInv

#print axioms LibChordInv.chord_inv
#print axioms LibChordInv.add_T
#print axioms LibChordInv.chord_symm
#print axioms LibChordInv.neg_on
