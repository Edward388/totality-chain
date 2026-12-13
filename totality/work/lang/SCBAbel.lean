/-
  lang/SCBAbel — SC_MAP step S11-B6 (abelian varieties), the linear-algebra core: the Künneth projectors of an
  abelian variety are algebraic because multiplication by m acts on H^i by m^i. In a ring S of operators (need not
  commute, lang/SCBC) let A be closed under +, ·, − and contain 1. If an operator T ∈ A (the correspondence [m]_*)
  acts as T = Σ_i c_i e_i on orthogonal idempotents e_i with Σ e_i = 1 and central weights c_i ∈ A, and
  Π_(i ≠ k) (c_k − c_i) has an inverse in A, then e_k ∈ A                                          (proj_of_op)
  (Lagrange interpolation, lang/SCBC.lagrange). The weights m^i are pairwise different for m ≥ 2:
      m^i < m^j for i < j                                                                             (pow_lt)
      i ≠ j ⇒ m^i ≠ m^j                                                                               (pow_ne)
  so the Vandermonde products Π_(i ≠ k) (m^k − m^i) are nonzero integers, invertible over ℚ.
    lt_mul_m, pow_pos2, pow_lt, pow_ne, proj_of_op
  Lean 4 core plus lang/SCBC; proofs by hand, no axioms.
-/
import lang.SCBC

namespace SCBAbel

open SCBC

theorem lt_mul_m (x m : Nat) (hx : 0 < x) (hm : 2 ≤ m) : x < x * m := by
  have h1 : x * 2 ≤ x * m := Nat.mul_le_mul_left x hm
  have h2 : x * 2 = x + x := by
    show x * 1 + x = x + x
    rw [Nat.mul_one]
  rw [h2] at h1
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hx x) h1

theorem pow_pos2 (m : Nat) (hm : 2 ≤ m) : ∀ i : Nat, 0 < m ^ i
  | 0 => Nat.zero_lt_one
  | i + 1 => Nat.mul_pos (pow_pos2 m hm i) (Nat.lt_of_lt_of_le (Nat.succ_pos 1) hm)

/-- **the powers of m ≥ 2 increase strictly.** -/
theorem pow_lt (m : Nat) (hm : 2 ≤ m) (i : Nat) : ∀ j : Nat, i < j → m ^ i < m ^ j
  | 0, h => absurd h (Nat.not_lt_zero i)
  | j + 1, h => by
    have hs : m ^ j < m ^ (j + 1) := lt_mul_m (m ^ j) m (pow_pos2 m hm j) hm
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with
    | inl hij => exact Nat.lt_trans (pow_lt m hm i j hij) hs
    | inr hij =>
      rw [hij]
      exact hs

/-- **different exponents give different weights.** -/
theorem pow_ne (m : Nat) (hm : 2 ≤ m) (i j : Nat) (hij : i = j → False) : m ^ i = m ^ j → False := fun e => by
  cases Nat.lt_or_ge i j with
  | inl h => exact Nat.lt_irrefl (m ^ i) (Nat.lt_of_lt_of_le (pow_lt m hm i j h) (Nat.le_of_eq e.symm))
  | inr h =>
    cases Nat.lt_or_eq_of_le h with
    | inl h' => exact Nat.lt_irrefl (m ^ j) (Nat.lt_of_lt_of_le (pow_lt m hm j i h') (Nat.le_of_eq e))
    | inr h' => exact hij h'.symm

section
variable {R : Type} (S : NRing R)

/-- **an algebraic operator acting by distinct scalars on the Künneth pieces makes every Künneth projector
  algebraic.** -/
theorem proj_of_op (A : R → Prop) (hadd : ∀ x y, A x → A y → A (S.add x y))
    (hmul : ∀ x y, A x → A y → A (S.mul x y)) (hneg : ∀ x, A x → A (S.neg x)) (hone : A S.one)
    (T : R) (hT : A T) (n : Nat) (c e : Nat → R) (hcA : ∀ i, A (c i)) (hc : ∀ i, Cen S (c i))
    (ho : Orth S n e) (hsum : sumN S e n = S.one) (hTe : T = hOp S c e n)
    (k : Nat) (hk : k < n) (l : List Nat) (hl : ∀ j, j < n → (j = k → False) → List.Mem j l)
    (d : R) (hdA : A d) (hd : S.mul d (prodR S (fun i => sb S (c k) (c i)) l) = S.one) : A (e k) := by
  have hP : A (prodR S (fun i => sb S (hOp S c e n) (c i)) l) := by
    rw [← hTe]
    exact closed_prod S A hmul hone _ (fun i => hadd _ _ hT (hneg _ (hcA i))) l
  have eq : e k = S.mul d (prodR S (fun i => sb S (hOp S c e n) (c i)) l) := by
    rw [lagrange S n c e hc ho hsum k hk l hl, ← S.mul_assoc, hd, S.one_mul]
  rw [eq]
  exact hmul _ _ hdA hP

end

end SCBAbel

#print axioms SCBAbel.lt_mul_m
#print axioms SCBAbel.pow_pos2
#print axioms SCBAbel.pow_lt
#print axioms SCBAbel.pow_ne
#print axioms SCBAbel.proj_of_op
