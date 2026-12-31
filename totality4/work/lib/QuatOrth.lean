/-
  lib/QuatOrth.lean — T46 shared library, cycle 125: multiplication by a unit quaternion is an orthogonal transformation of ℝ⁴.

  q = a + bi + cj + dk (any commutative ring), N = a² + b² + c² + d²:
    Lq, Rq               4×4 matrices of x ↦ q x, x ↦ x q
    sumK, Orth           same definitions as totality3 ym/GaussRot (Σ_{m<n} O_im O_lm = δ_il)
    orth_L, orth_R       N = 1 ⇒ Orth 4 (Lq), Orth 4 (Rq)
    four_squares         Euler's four-square identity (multiplicativity of the quaternion norm)
  (agent3 YM_LOG cycle 150 "Next: unit quaternions act orthogonally on ℝ⁴" — in a form that plugs directly into GaussRot.rot_inv.)

  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.RingTac

namespace LibQuatOrth
open DetChain LibRing

variable {R : Type} (K : CRing R)

/-- Same definition as totality3 ym/GaussRot.sumK. -/
def sumK (f : Nat → R) : Nat → R
  | 0 => K.zero
  | m + 1 => K.add (sumK f m) (f m)

/-- Same definition as totality3 ym/GaussRot.Orth. -/
def Orth (n : Nat) (O : Nat → Nat → R) : Prop :=
  ∀ i l, i < n → l < n → sumK K (fun m => K.mul (O i m) (O l m)) n = if i = l then K.one else K.zero

def Lq (a b c d : R) : Nat → Nat → R
  | 0, 0 => a
  | 0, 1 => (K.neg b)
  | 0, 2 => (K.neg c)
  | 0, 3 => (K.neg d)
  | 1, 0 => b
  | 1, 1 => a
  | 1, 2 => (K.neg d)
  | 1, 3 => c
  | 2, 0 => c
  | 2, 1 => d
  | 2, 2 => a
  | 2, 3 => (K.neg b)
  | 3, 0 => d
  | 3, 1 => (K.neg c)
  | 3, 2 => b
  | 3, 3 => a
  | _, _ => K.zero

def Rq (a b c d : R) : Nat → Nat → R
  | 0, 0 => a
  | 0, 1 => (K.neg b)
  | 0, 2 => (K.neg c)
  | 0, 3 => (K.neg d)
  | 1, 0 => b
  | 1, 1 => a
  | 1, 2 => d
  | 1, 3 => (K.neg c)
  | 2, 0 => c
  | 2, 1 => (K.neg d)
  | 2, 2 => a
  | 2, 3 => b
  | 3, 0 => d
  | 3, 1 => c
  | 3, 2 => (K.neg b)
  | 3, 3 => a
  | _, _ => K.zero

theorem lt4 {i : Nat} (h : i < 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  cases i with
  | zero => exact Or.inl rfl
  | succ i => cases i with
    | zero => exact Or.inr (Or.inl rfl)
    | succ i => cases i with
      | zero => exact Or.inr (Or.inr (Or.inl rfl))
      | succ i => cases i with
        | zero => exact Or.inr (Or.inr (Or.inr rfl))
        | succ i =>
          have h4 : 4 ≤ i + 4 := Nat.le_add_left 4 i
          exact absurd (Nat.lt_of_lt_of_le h (Nat.le_refl _)) (fun h' => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h' h4))

/-- **Left multiplication is orthogonal.** -/
theorem orth_L (a b c d : R) (hN : K.add (K.add (K.add (K.mul a a) (K.mul b b)) (K.mul c c)) (K.mul d d) = K.one) :
    Orth K 4 (Lq K a b c d) := by
  intro i l hi hl
  rcases lt4 hi with rfl | rfl | rfl | rfl <;> rcases lt4 hl with rfl | rfl | rfl | rfl
  · show (K.add (K.add (K.add (K.add K.zero (K.mul a a)) (K.mul (K.neg b) (K.neg b))) (K.mul (K.neg c) (K.neg c))) (K.mul (K.neg d) (K.neg d))) = K.one
    rw [← hN]; lib_ring
  · show (K.add (K.add (K.add (K.add K.zero (K.mul a b)) (K.mul (K.neg b) a)) (K.mul (K.neg c) (K.neg d))) (K.mul (K.neg d) c)) = K.zero
    lib_ring
  · show (K.add (K.add (K.add (K.add K.zero (K.mul a c)) (K.mul (K.neg b) d)) (K.mul (K.neg c) a)) (K.mul (K.neg d) (K.neg b))) = K.zero
    lib_ring
  · show (K.add (K.add (K.add (K.add K.zero (K.mul a d)) (K.mul (K.neg b) (K.neg c))) (K.mul (K.neg c) b)) (K.mul (K.neg d) a)) = K.zero
    lib_ring
  · show (K.add (K.add (K.add (K.add K.zero (K.mul b a)) (K.mul a (K.neg b))) (K.mul (K.neg d) (K.neg c))) (K.mul c (K.neg d))) = K.zero
    lib_ring
  · show (K.add (K.add (K.add (K.add K.zero (K.mul b b)) (K.mul a a)) (K.mul (K.neg d) (K.neg d))) (K.mul c c)) = K.one
    rw [← hN]; lib_ring
  · show (K.add (K.add (K.add (K.add K.zero (K.mul b c)) (K.mul a d)) (K.mul (K.neg d) a)) (K.mul c (K.neg b))) = K.zero
    lib_ring
  · show (K.add (K.add (K.add (K.add K.zero (K.mul b d)) (K.mul a (K.neg c))) (K.mul (K.neg d) b)) (K.mul c a)) = K.zero
    lib_ring
  · show (K.add (K.add (K.add (K.add K.zero (K.mul c a)) (K.mul d (K.neg b))) (K.mul a (K.neg c))) (K.mul (K.neg b) (K.neg d))) = K.zero
    lib_ring
  · show (K.add (K.add (K.add (K.add K.zero (K.mul c b)) (K.mul d a)) (K.mul a (K.neg d))) (K.mul (K.neg b) c)) = K.zero
    lib_ring
  · show (K.add (K.add (K.add (K.add K.zero (K.mul c c)) (K.mul d d)) (K.mul a a)) (K.mul (K.neg b) (K.neg b))) = K.one
    rw [← hN]; lib_ring
  · show (K.add (K.add (K.add (K.add K.zero (K.mul c d)) (K.mul d (K.neg c))) (K.mul a b)) (K.mul (K.neg b) a)) = K.zero
    lib_ring
  · show (K.add (K.add (K.add (K.add K.zero (K.mul d a)) (K.mul (K.neg c) (K.neg b))) (K.mul b (K.neg c))) (K.mul a (K.neg d))) = K.zero
    lib_ring
  · show (K.add (K.add (K.add (K.add K.zero (K.mul d b)) (K.mul (K.neg c) a)) (K.mul b (K.neg d))) (K.mul a c)) = K.zero
    lib_ring
  · show (K.add (K.add (K.add (K.add K.zero (K.mul d c)) (K.mul (K.neg c) d)) (K.mul b a)) (K.mul a (K.neg b))) = K.zero
    lib_ring
  · show (K.add (K.add (K.add (K.add K.zero (K.mul d d)) (K.mul (K.neg c) (K.neg c))) (K.mul b b)) (K.mul a a)) = K.one
    rw [← hN]; lib_ring

/-- **Right multiplication is orthogonal.** -/
theorem orth_R (a b c d : R) (hN : K.add (K.add (K.add (K.mul a a) (K.mul b b)) (K.mul c c)) (K.mul d d) = K.one) :
    Orth K 4 (Rq K a b c d) := by
  intro i l hi hl
  rcases lt4 hi with rfl | rfl | rfl | rfl <;> rcases lt4 hl with rfl | rfl | rfl | rfl
  · show (K.add (K.add (K.add (K.add K.zero (K.mul a a)) (K.mul (K.neg b) (K.neg b))) (K.mul (K.neg c) (K.neg c))) (K.mul (K.neg d) (K.neg d))) = K.one
    rw [← hN]; lib_ring
  · show (K.add (K.add (K.add (K.add K.zero (K.mul a b)) (K.mul (K.neg b) a)) (K.mul (K.neg c) d)) (K.mul (K.neg d) (K.neg c))) = K.zero
    lib_ring
  · show (K.add (K.add (K.add (K.add K.zero (K.mul a c)) (K.mul (K.neg b) (K.neg d))) (K.mul (K.neg c) a)) (K.mul (K.neg d) b)) = K.zero
    lib_ring
  · show (K.add (K.add (K.add (K.add K.zero (K.mul a d)) (K.mul (K.neg b) c)) (K.mul (K.neg c) (K.neg b))) (K.mul (K.neg d) a)) = K.zero
    lib_ring
  · show (K.add (K.add (K.add (K.add K.zero (K.mul b a)) (K.mul a (K.neg b))) (K.mul d (K.neg c))) (K.mul (K.neg c) (K.neg d))) = K.zero
    lib_ring
  · show (K.add (K.add (K.add (K.add K.zero (K.mul b b)) (K.mul a a)) (K.mul d d)) (K.mul (K.neg c) (K.neg c))) = K.one
    rw [← hN]; lib_ring
  · show (K.add (K.add (K.add (K.add K.zero (K.mul b c)) (K.mul a (K.neg d))) (K.mul d a)) (K.mul (K.neg c) b)) = K.zero
    lib_ring
  · show (K.add (K.add (K.add (K.add K.zero (K.mul b d)) (K.mul a c)) (K.mul d (K.neg b))) (K.mul (K.neg c) a)) = K.zero
    lib_ring
  · show (K.add (K.add (K.add (K.add K.zero (K.mul c a)) (K.mul (K.neg d) (K.neg b))) (K.mul a (K.neg c))) (K.mul b (K.neg d))) = K.zero
    lib_ring
  · show (K.add (K.add (K.add (K.add K.zero (K.mul c b)) (K.mul (K.neg d) a)) (K.mul a d)) (K.mul b (K.neg c))) = K.zero
    lib_ring
  · show (K.add (K.add (K.add (K.add K.zero (K.mul c c)) (K.mul (K.neg d) (K.neg d))) (K.mul a a)) (K.mul b b)) = K.one
    rw [← hN]; lib_ring
  · show (K.add (K.add (K.add (K.add K.zero (K.mul c d)) (K.mul (K.neg d) c)) (K.mul a (K.neg b))) (K.mul b a)) = K.zero
    lib_ring
  · show (K.add (K.add (K.add (K.add K.zero (K.mul d a)) (K.mul c (K.neg b))) (K.mul (K.neg b) (K.neg c))) (K.mul a (K.neg d))) = K.zero
    lib_ring
  · show (K.add (K.add (K.add (K.add K.zero (K.mul d b)) (K.mul c a)) (K.mul (K.neg b) d)) (K.mul a (K.neg c))) = K.zero
    lib_ring
  · show (K.add (K.add (K.add (K.add K.zero (K.mul d c)) (K.mul c (K.neg d))) (K.mul (K.neg b) a)) (K.mul a b)) = K.zero
    lib_ring
  · show (K.add (K.add (K.add (K.add K.zero (K.mul d d)) (K.mul c c)) (K.mul (K.neg b) (K.neg b))) (K.mul a a)) = K.one
    rw [← hN]; lib_ring

/-- **Euler's four-square identity.** -/
theorem four_squares (a b c d x y z w : R) :
    K.mul (K.add (K.add (K.add (K.mul a a) (K.mul b b)) (K.mul c c)) (K.mul d d))
      (K.add (K.add (K.add (K.mul x x) (K.mul y y)) (K.mul z z)) (K.mul w w))
    = K.add (K.add (K.add
        (K.mul (K.add (K.add (K.add (K.mul a x) (K.neg (K.mul b y))) (K.neg (K.mul c z))) (K.neg (K.mul d w)))
               (K.add (K.add (K.add (K.mul a x) (K.neg (K.mul b y))) (K.neg (K.mul c z))) (K.neg (K.mul d w))))
        (K.mul (K.add (K.add (K.add (K.mul a y) (K.mul b x)) (K.mul c w)) (K.neg (K.mul d z)))
               (K.add (K.add (K.add (K.mul a y) (K.mul b x)) (K.mul c w)) (K.neg (K.mul d z)))))
        (K.mul (K.add (K.add (K.add (K.mul a z) (K.neg (K.mul b w))) (K.mul c x)) (K.mul d y))
               (K.add (K.add (K.add (K.mul a z) (K.neg (K.mul b w))) (K.mul c x)) (K.mul d y))))
        (K.mul (K.add (K.add (K.add (K.mul a w) (K.mul b z)) (K.neg (K.mul c y))) (K.mul d x))
               (K.add (K.add (K.add (K.mul a w) (K.mul b z)) (K.neg (K.mul c y))) (K.mul d x))) := by
  lib_ring

end LibQuatOrth

#print axioms LibQuatOrth.orth_L
#print axioms LibQuatOrth.orth_R
#print axioms LibQuatOrth.four_squares

#print axioms LibQuatOrth.lt4
