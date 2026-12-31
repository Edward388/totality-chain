/-
  ym/EndSwap — T45, CL1-b3 (Band0, region of BandP, step 47m-10m): the ends of two paths are exchanged by shifting them in opposite directions.
  V1, V2 are kernels ≥ 0, α_t and β_t the shifts of the first and of the second path at the time t, and E_t a weight ≥ 0 of the two points at the time t.
    Stp      one step: V1(x,y) V1(x',y') E_{t+1}(y,y') ≤ c_t E_t(x,x') V2(α_t x, α_{t+1} y) V2(β_t x', β_{t+1} y')
    Ivr      the sums over the points between do not change under the shift, asked only for the integrands made of V2
    swap     **then the same holds for the powers, with the product of the c_t and with E at the two end times only**
    ends     if α_0 = β_0 = id, α_T z = z0 and β_T z0 = z:  V1^T(y,z) V1^T(o,z0) E_T(z,z0) ≤ (Π c) E_0(y,o) V2^T(y,z0) V2^T(o,z)
  For a quadratic action the terms linear in the shift are put into E: with the shift along a classical solution they leave a term at the two end times only.
  Ivr holds for a sum which is exact for polynomials when V2 is a polynomial kernel; V1 may be cut by any function.
  Nothing is said here about the step inequality for the box, which is OPEN.  Lean 4 core only, no axioms.
-/
import ym.CrossTwo

namespace EndSwap

open YMChain UVRec GaussSum CellLoss CubeMono

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) {A : Type} (w : A → R) (l : List A) (V1 V2 : A → A → R) (α β : Nat → A → A) (E : Nat → A → A → R) (c : Nat → R)

/-- **one step (open for the box)** -/
def Stp : Prop := ∀ t x x' y y', O.le (K.mul (K.mul (V1 x y) (V1 x' y')) (E (t + 1) y y'))
  (K.mul (c t) (K.mul (E t x x') (K.mul (V2 (α t x) (α (t + 1) y)) (V2 (β t x') (β (t + 1) y')))))

/-- the sums do not see the shift γ -/
def Ivr (γ : Nat → A → A) : Prop := ∀ t n u v, I K w l (fun z => K.mul (V2 u (γ t z)) (pow K w V2 l n (γ t z) v)) = I K w l (fun z => K.mul (V2 u z) (pow K w V2 l n z v))

/-- the product of the constants from the time t on -/
def pc (c : Nat → R) (t : Nat) : Nat → R
  | 0 => c t
  | n + 1 => K.mul (c t) (pc c (t + 1) n)

theorem pc_nn (c0 : ∀ t, O.le K.zero (c t)) : ∀ n t, O.le K.zero (pc K c t n)
  | 0, t => c0 t
  | n + 1, t => O.mul_nonneg _ _ (c0 t) (pc_nn c0 n (t + 1))

/-- the product of two sums -/
theorem two_I (f g : A → R) (e : R) : K.mul (K.mul (I K w l f) (I K w l g)) e = I K w l (fun z => I K w l (fun z' => K.mul (K.mul (f z) (g z')) e)) := by
  have a : ∀ z, I K w l (fun z' => K.mul (K.mul (f z) (g z')) e) = K.mul (K.mul (I K w l g) e) (f z) := fun z => by
    refine (I_cg K w l _ (fun z' => K.mul (K.mul (f z) e) (g z')) (fun z' => by
      generalize f z = x1
      generalize g z' = x2
      lib_ring)).trans ?_
    rw [I_c]
    generalize f z = x1
    generalize I K w l g = x2
    lib_ring
  rw [I_cg K w l _ _ a, I_c]
  generalize I K w l f = x1
  generalize I K w l g = x2
  lib_ring

variable (w0 : ∀ z, O.le K.zero (w z)) (V10 : ∀ x y, O.le K.zero (V1 x y)) (V20 : ∀ x y, O.le K.zero (V2 x y)) (c0 : ∀ t, O.le K.zero (c t))
  (S : Stp K O V1 V2 α β E c) (ia : Ivr K w l V2 α) (ib : Ivr K w l V2 β)

include w0 V10 V20 c0 S ia ib in
/-- **the exchange for the powers** -/
theorem swap : ∀ n t x x' y y', O.le (K.mul (K.mul (pow K w V1 l n x y) (pow K w V1 l n x' y')) (E (t + n + 1) y y'))
    (K.mul (pc K c t n) (K.mul (E t x x') (K.mul (pow K w V2 l n (α t x) (α (t + n + 1) y)) (pow K w V2 l n (β t x') (β (t + n + 1) y')))))
  | 0, t, x, x', y, y' => S t x x' y y'
  | n + 1, t, x, x', y, y' => by
    have ih := swap n (t + 1)
    rw [show t + (n + 1) + 1 = t + 1 + n + 1 by lib_nat]
    have p2 := PathShift.pow_nn K O w V2 l w0 V20 n
    have e2 : K.mul (pc K c t (n + 1)) (K.mul (E t x x') (K.mul (pow K w V2 l (n + 1) (α t x) (α (t + 1 + n + 1) y)) (pow K w V2 l (n + 1) (β t x') (β (t + 1 + n + 1) y')))) =
        I K w l (fun z => I K w l (fun z' => K.mul (K.mul (K.mul (V2 (α t x) (α (t + 1) z)) (pow K w V2 l n (α (t + 1) z) (α (t + 1 + n + 1) y)))
          (K.mul (V2 (β t x') (β (t + 1) z')) (pow K w V2 l n (β (t + 1) z') (β (t + 1 + n + 1) y')))) (K.mul (pc K c t (n + 1)) (E t x x')))) := by
      rw [← two_I K w l (fun z => K.mul (V2 (α t x) (α (t + 1) z)) (pow K w V2 l n (α (t + 1) z) (α (t + 1 + n + 1) y)))
        (fun z' => K.mul (V2 (β t x') (β (t + 1) z')) (pow K w V2 l n (β (t + 1) z') (β (t + 1 + n + 1) y'))),
        ia (t + 1) n (α t x) (α (t + 1 + n + 1) y), ib (t + 1) n (β t x') (β (t + 1 + n + 1) y'), PowSym.pow_s, PowSym.pow_s]
      generalize I K w l (fun z => K.mul (V2 (α t x) z) (pow K w V2 l n z (α (t + 1 + n + 1) y))) = x1
      generalize I K w l (fun z => K.mul (V2 (β t x') z) (pow K w V2 l n z (β (t + 1 + n + 1) y'))) = x2
      generalize pc K c t (n + 1) = x3
      generalize E t x x' = x4
      lib_ring
    rw [e2, PowSym.pow_s, PowSym.pow_s, two_I]
    refine I_mo K O w l w0 _ _ (fun z => I_mo K O w l w0 _ _ (fun z' => ?_))
    have a := O.mul_nonneg _ _ (O.mul_nonneg _ _ (V10 x z) (V10 x' z')) (to_sub K O _ _ (ih z z' y y'))
    have b := O.mul_nonneg _ _ (O.mul_nonneg _ _ (pc_nn K O c c0 n (t + 1)) (O.mul_nonneg _ _ (p2 (α (t + 1) z) (α (t + 1 + n + 1) y)) (p2 (β (t + 1) z') (β (t + 1 + n + 1) y'))))
      (to_sub K O _ _ (S t x x' z z'))
    refine of_cert K O _ _ _ (nn_add K O _ _ a b) ?_
    show K.add (K.mul (K.mul (K.mul (V2 (α t x) (α (t + 1) z)) (pow K w V2 l n (α (t + 1) z) (α (t + 1 + n + 1) y)))
          (K.mul (V2 (β t x') (β (t + 1) z')) (pow K w V2 l n (β (t + 1) z') (β (t + 1 + n + 1) y')))) (K.mul (K.mul (c t) (pc K c (t + 1) n)) (E t x x')))
        (K.neg (K.mul (K.mul (K.mul (V1 x z) (pow K w V1 l n z y)) (K.mul (V1 x' z') (pow K w V1 l n z' y'))) (E (t + 1 + n + 1) y y'))) = _
    generalize V2 (α t x) (α (t + 1) z) = x1
    generalize pow K w V2 l n (α (t + 1) z) (α (t + 1 + n + 1) y) = x2
    generalize V2 (β t x') (β (t + 1) z') = x3
    generalize pow K w V2 l n (β (t + 1) z') (β (t + 1 + n + 1) y') = x4
    generalize pc K c (t + 1) n = x5
    generalize E t x x' = x6
    generalize V1 x z = x7
    generalize pow K w V1 l n z y = x8
    generalize V1 x' z' = x9
    generalize pow K w V1 l n z' y' = x10
    generalize E (t + 1 + n + 1) y y' = x11
    generalize E (t + 1) z z' = x12
    generalize c t = x13
    lib_ring

include w0 V10 V20 c0 S ia ib in
/-- **the two ends exchanged** -/
theorem ends (n : Nat) (y z o z0 : A) (a0 : α 0 y = y) (b0 : β 0 o = o) (aT : α (n + 1) z = z0) (bT : β (n + 1) z0 = z) :
    O.le (K.mul (K.mul (pow K w V1 l n y z) (pow K w V1 l n o z0)) (E (n + 1) z z0))
      (K.mul (pc K c 0 n) (K.mul (E 0 y o) (K.mul (pow K w V2 l n y z0) (pow K w V2 l n o z)))) := by
  have h := swap K O w l V1 V2 α β E c w0 V10 V20 c0 S ia ib n 0 y o z z0
  rw [show (0 + n + 1 : Nat) = n + 1 by rw [Nat.zero_add], a0, b0, aT, bT] at h
  exact h

end EndSwap
#print axioms EndSwap.pc_nn
#print axioms EndSwap.two_I
#print axioms EndSwap.swap
#print axioms EndSwap.ends
