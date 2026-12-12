/-
  lib/HeckeEigInd.lean — T46 shared library (G1491–G1492, agent1 T51): multiplicity one and linear independence of eigenforms.

    eig_coef     T_n a = λ_n·a on x > 0 (all n > 0)  ⇒  a(n) = λ_n·a(1)        (so a(1) = 0 ⇒ a = 0 on n > 0)
    lin_indep    over a ring without zero divisors: normalized eigen sequences A_0, …, A_(k−1)
                 (A_i(1) = 1, T_n A_i = A_i(n)·A_i), pairwise different at some n > 0,
                 Σ_i α_i A_i(x) = 0 for all x > 0  ⇒  every α_i = 0
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.HeckeOpComm

namespace LibHeckeEigInd
open DetChain LibRing LibSum LibHeckeOpMul LibHeckeOpLin

variable {R : Type} (K : CRing R)

theorem eig_coef (c a : Nat → R) (hc1 : c 1 = K.one) (l : Nat → R)
    (heig : ∀ n, 0 < n → ∀ y, 0 < y → T K c n a y = K.mul (l n) (a y)) {n : Nat} (hn : 0 < n) :
    a n = K.mul (l n) (a 1) := by
  rw [← LibHeckeOpComm.tn_at_one K c a hc1 hn]
  exact heig n hn 1 (Nat.zero_lt_succ 0)

theorem eq_of_sub (u v : R) (h : K.add u (K.neg v) = K.zero) : u = v := by
  have e : u = K.add (K.add u (K.neg v)) v := by lib_ring
  rw [e, h]; lib_ring

/-- T_n applied to a relation that vanishes on positive arguments. -/
theorem T_rel (c : Nat → R) (α : Nat → R) (A : Nat → Nat → R) (k : Nat)
    (hrel : ∀ x, 0 < x → sum (toSemi K) (fun i => K.mul (α i) (A i x)) (rng k) = K.zero)
    {n x : Nat} (hn : 0 < n) (hx : 0 < x) :
    sum (toSemi K) (fun i => K.mul (α i) (T K c n (A i) x)) (rng k) = K.zero := by
  have h0 := T_congr K c hn hx (fun y => sum (toSemi K) (fun i => K.mul (α i) (A i y)) (rng k)) (fun _ => K.zero) hrel
  rw [T_zero, T_sum K c n (fun i y => K.mul (α i) (A i y)) x] at h0
  rw [← h0]
  exact sum_ext (toSemi K) _ _ (fun i => (T_smul K c n (α i) (A i) x).symm) _

theorem sum_zero_l : ∀ l : List Nat, sum (toSemi K) (fun _ => K.zero) l = K.zero
  | [] => rfl
  | _ :: l => by
    show K.add K.zero (sum (toSemi K) (fun _ => K.zero) l) = K.zero
    rw [sum_zero_l l]; lib_ring

theorem lin_indep (c : Nat → R) (nzd : ∀ u v, K.mul u v = K.zero → u = K.zero ∨ v = K.zero)
    (A : Nat → Nat → R) :
    ∀ k, (∀ i, i < k → A i 1 = K.one) →
      (∀ i, i < k → ∀ n, 0 < n → ∀ y, 0 < y → T K c n (A i) y = K.mul (A i n) (A i y)) →
      (∀ i j, i < k → j < k → i ≠ j → ∃ n, 0 < n ∧ A i n ≠ A j n) →
      ∀ α : Nat → R, (∀ x, 0 < x → sum (toSemi K) (fun i => K.mul (α i) (A i x)) (rng k) = K.zero) →
      ∀ i, i < k → α i = K.zero
  | 0, _, _, _, _, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | k + 1, h1, heig, hdist, α, hrel, i0, hi0 => by
    -- for each n > 0: Σ_{i<k} α_i (A_i(n) − A_k(n)) A_i(x) = 0
    have step : ∀ n, 0 < n → ∀ i, i < k → K.mul (α i) (K.add (A i n) (K.neg (A k n))) = K.zero := by
      intro n hn
      refine lin_indep c nzd A k (fun i hi => h1 i (Nat.lt_succ_of_lt hi))
        (fun i hi => heig i (Nat.lt_succ_of_lt hi))
        (fun i j hi hj => hdist i j (Nat.lt_succ_of_lt hi) (Nat.lt_succ_of_lt hj))
        (fun i => K.mul (α i) (K.add (A i n) (K.neg (A k n)))) (fun x hx => ?_)
      have hT := T_rel K c α A (k + 1) hrel hn hx
      have hS := hrel x hx
      rw [sum_ext_mem (toSemi K) _ (fun i => K.mul (α i) (K.mul (A i n) (A i x))) _ (fun i hi => by
        have hik := LibBinom.mem_rng hi
        show K.mul (α i) (T K c n (A i) x) = _
        rw [heig i hik n hn x hx])] at hT
      have hS' : sum (toSemi K) (fun i => K.mul (K.neg (A k n)) (K.mul (α i) (A i x))) (rng (k + 1)) = K.zero := by
        refine (mul_sum (toSemi K) (K.neg (A k n)) _ _).symm.trans ?_
        show K.mul (K.neg (A k n)) (sum (toSemi K) (fun i => K.mul (α i) (A i x)) (rng (k + 1))) = K.zero
        rw [hS]; generalize A k n = Z; lib_ring
      have hsum := sum_add (toSemi K) (fun i => K.mul (α i) (K.mul (A i n) (A i x)))
        (fun i => K.mul (K.neg (A k n)) (K.mul (α i) (A i x))) (rng (k + 1))
      rw [hT, hS'] at hsum
      have last : K.add (K.mul (α k) (K.mul (A k n) (A k x))) (K.mul (K.neg (A k n)) (K.mul (α k) (A k x))) = K.zero := by
        generalize α k = a; generalize A k n = b; generalize A k x = d; lib_ring
      show sum (toSemi K) (fun i => K.mul (K.mul (α i) (K.add (A i n) (K.neg (A k n)))) (A i x)) (rng k) = K.zero
      have e2 : sum (toSemi K) (fun i => K.mul (K.mul (α i) (K.add (A i n) (K.neg (A k n)))) (A i x)) (rng k)
          = sum (toSemi K) (fun i => K.add (K.mul (α i) (K.mul (A i n) (A i x))) (K.mul (K.neg (A k n)) (K.mul (α i) (A i x))))
              (rng k) :=
        sum_ext (toSemi K) _ _ (fun i => by
          show _ = K.add (K.mul (α i) (K.mul (A i n) (A i x))) (K.mul (K.neg (A k n)) (K.mul (α i) (A i x)))
          generalize α i = a; generalize A i n = b; generalize A k n = b'; generalize A i x = d; lib_ring) _
      rw [e2]
      have h3 : K.add (sum (toSemi K) (fun i => K.add (K.mul (α i) (K.mul (A i n) (A i x)))
          (K.mul (K.neg (A k n)) (K.mul (α i) (A i x)))) (rng k))
          (K.add (K.mul (α k) (K.mul (A k n) (A k x))) (K.mul (K.neg (A k n)) (K.mul (α k) (A k x))))
          = K.add K.zero K.zero := (sum_rng_succ (toSemi K) _ k).symm.trans hsum
      rw [last] at h3
      generalize sum (toSemi K) (fun i => K.add (K.mul (α i) (K.mul (A i n) (A i x)))
          (K.mul (K.neg (A k n)) (K.mul (α i) (A i x)))) (rng k) = Z at h3 ⊢
      have e4 : Z = K.add Z K.zero := by lib_ring
      rw [e4, h3]; lib_ring
    -- every α_i (i < k) vanishes
    have hlow : ∀ i, i < k → α i = K.zero := fun i hi => by
      obtain ⟨n, hn, hne⟩ := hdist i k (Nat.lt_succ_of_lt hi) (Nat.lt_succ_self k) (Nat.ne_of_lt hi)
      cases nzd _ _ (step n hn i hi) with
      | inl h => exact h
      | inr h => exact absurd (eq_of_sub K _ _ h) hne
    -- then α_k A_k(1) = 0
    have hk : α k = K.zero := by
      have hS := hrel 1 (Nat.zero_lt_succ 0)
      rw [sum_rng_succ (toSemi K), sum_ext_mem (toSemi K) _ (fun _ => K.zero) _ (fun i hi => by
        have hik := LibBinom.mem_rng hi
        show K.mul (α i) (A i 1) = K.zero
        rw [hlow i hik]; generalize A i 1 = z; lib_ring), h1 k (Nat.lt_succ_self k)] at hS
      have hz : sum (toSemi K) (fun _ => K.zero) (rng k) = K.zero := sum_zero_l K (rng k)
      rw [hz] at hS
      have e : α k = K.add K.zero (K.mul (α k) K.one) := by lib_ring
      rw [e]; exact hS
    cases Nat.lt_or_ge i0 k with
    | inl h => exact hlow i0 h
    | inr h =>
      have : i0 = k := Nat.le_antisymm (Nat.le_of_lt_succ hi0) h
      rw [this]; exact hk

end LibHeckeEigInd

#print axioms LibHeckeEigInd.eig_coef
#print axioms LibHeckeEigInd.eq_of_sub
#print axioms LibHeckeEigInd.T_rel
#print axioms LibHeckeEigInd.sum_zero_l
#print axioms LibHeckeEigInd.lin_indep
