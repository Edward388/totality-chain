/-
  lib/TPInv.lean — T46 shared library, cycle 761 (G673, G674): inverse of an element with constant term 1 in the truncated polynomial ring.

    Bs a k        approximating sequence correct up to k (structural recursion): b₀ = 1, b_{k+1} = −Σ_{i≤k} a_{i+1} b_{k−i}
    binv a j      = Bs a j j
    bs_stable     j ≤ k ⇒ Bs a k j = Bs a j j
    cv_binv       a₀ = 1 ⇒ a ∗ binv a = (1, 0, 0, …)   (at the coefficient-sequence level)
    tinv u        u⁻¹ ∈ TP N;  mul_tinv: coeff u 0 = 1 ⇒ u·u⁻¹ = 1
    inv_unique    any commutative ring: uv = 1, uw = 1 ⇒ v = w
    inv_mul       uv' = 1, wv'' = 1 ⇒ (uw)(v'v'') = 1
  Lean 4 core only, no axioms.
-/
import lib.CharTrz

namespace LibTPInv
open DetChain LibRing LibNewton LibCvAlg LibTPoly LibTPChar

variable {R : Type} (K : CRing R)

def Bs (a : Nat → R) : Nat → Nat → R
  | 0 => dl K K.one
  | k + 1 => fun j => cond (Nat.beq j (k + 1)) (K.neg (cv K (fun i => a (i + 1)) (Bs a k) k)) (Bs a k j)

def binv (a : Nat → R) (j : Nat) : R := Bs K a j j

theorem bs_stable (a : Nat → R) : ∀ k j, j ≤ k → Bs K a k j = Bs K a j j
  | 0, j, h => by rw [Nat.le_antisymm h (Nat.zero_le j)]
  | k + 1, j, h => by
    cases Nat.decEq j (k + 1) with
    | isTrue e => rw [e]
    | isFalse e =>
      have hjk : j ≤ k := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h e)
      show cond (Nat.beq j (k + 1)) _ _ = _
      rw [LibCharDiagz.beq_ne j (k + 1) e]
      exact bs_stable a k j hjk

/-- **a₀ = 1 ⇒ a ∗ a⁻¹ = δ₀.** -/
theorem cv_binv (a : Nat → R) (h0 : a 0 = K.one) : ∀ k, cv K a (binv K a) k = dl K K.one k
  | 0 => by
    show K.mul (a 0) (Bs K a 0 0) = K.one
    rw [h0]; show K.mul K.one K.one = K.one; lib_ring
  | k + 1 => by
    show K.add (K.mul (a 0) (binv K a (k + 1))) (cv K (fun i => a (i + 1)) (binv K a) k) = K.zero
    have e1 : binv K a (k + 1) = K.neg (cv K (fun i => a (i + 1)) (Bs K a k) k) := by
      show cond (Nat.beq (k + 1) (k + 1)) _ _ = _; rw [LibCharDiagz.beq_self]; rfl
    have e2 : cv K (fun i => a (i + 1)) (binv K a) k = cv K (fun i => a (i + 1)) (Bs K a k) k :=
      LibTraceDet.cv_congr_le K k _ _ _ _ (fun _ _ => rfl) (fun i hi => (bs_stable K a k i hi).symm)
    rw [e1, e2, h0]
    generalize cv K (fun i => a (i + 1)) (Bs K a k) k = c; lib_ring

def tinv (N : Nat) (u : TP R N) : TP R N := build N (binv K (coeff K N u))

/-- **Constant term 1 ⇒ u·u⁻¹ = 1.** -/
theorem mul_tinv (N : Nat) (u : TP R N) (h0 : coeff K N u 0 = K.one) : (tpR K N).mul u (tinv K N u) = (tpR K N).one :=
  build_ext N _ _ (fun k hk => by
    show cv K (coeff K N u) (coeff K N (build N (binv K (coeff K N u)))) k = dl K K.one k
    rw [cv_build_r K N _ _ k hk]
    exact cv_binv K _ h0 k)

/-- **Uniqueness of inverses (any commutative ring).** -/
theorem inv_unique {S : Type} (L : CRing S) (u v w : S) (hv : L.mul u v = L.one) (hw : L.mul u w = L.one) : v = w :=
  calc v = L.mul v L.one := ((L.mul_comm v L.one).trans (L.one_mul v)).symm
    _ = L.mul v (L.mul u w) := by rw [hw]
    _ = L.mul (L.mul u v) w := by rw [← L.mul_assoc, L.mul_comm v u]
    _ = w := by rw [hv]; exact L.one_mul w

theorem inv_mul {S : Type} (L : CRing S) (u v w z : S) (hv : L.mul u v = L.one) (hz : L.mul w z = L.one) :
    L.mul (L.mul u w) (L.mul v z) = L.one := by
  calc L.mul (L.mul u w) (L.mul v z) = L.mul (L.mul u v) (L.mul w z) := by
        rw [L.mul_assoc, L.mul_assoc, ← L.mul_assoc w v z, L.mul_comm w v, L.mul_assoc v w z]
    _ = L.one := by rw [hv, hz]; exact L.one_mul L.one

end LibTPInv

#print axioms LibTPInv.cv_binv
#print axioms LibTPInv.mul_tinv
#print axioms LibTPInv.inv_unique
#print axioms LibTPInv.inv_mul

#print axioms LibTPInv.bs_stable
