/-
  lib/acc/AccAffChain.lean — T46 shared library, P vs NP cell 5' (round 1327, the forced-set iteration stops).
  aff_chain: affine conditions (c i, b i) on F_2^k and points d j with P i j := c i . d j + b i (over F_2): if every
  point satisfies the earlier conditions (P i j = false for i < j < N) and violates its own (P i i = true), then
  N <= k + 1. Proof: k + 2 augmented vectors (c i, b i) in F_2^(k+1) are dependent (AccF2Dep.dep_f2); pair the
  relation with the point of its largest index. Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccF2Shrink
import lib.acc.AccF2Dep
namespace LibAccAffChain
open LibAccF2Alt (bx xs xs_bx xs_and xs_congr and_bx and_assoc' and_comm' beq_self)
open LibAccF2Shrink (xs_swap xs_allf xs_single)

def Pr (k : Nat) (c : Nat → Nat → Bool) (b : Nat → Bool) (d : Nat → Nat → Bool) (i j : Nat) : Bool :=
  bx (xs (fun t => c i t && d j t) k) (b i)

theorem and_xs (a : Bool) (f : Nat → Bool) (n : Nat) : (a && xs f n) = xs (fun p => a && f p) n := by
  rw [and_comm', ← xs_and]
  exact xs_congr _ _ n (fun p _ => and_comm' _ _)

/-- Largest index with x true. -/
theorem top_true (x : Nat → Bool) : ∀ M : Nat, (∃ i, i < M ∧ x i = true) →
    ∃ i0, i0 < M ∧ x i0 = true ∧ ∀ i, i0 < i → i < M → x i = false
  | 0, ⟨_, h, _⟩ => absurd h (Nat.not_lt_zero _)
  | M + 1, ⟨i, hi, hx⟩ => by
    cases e : x M
    · have hi' : i < M := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hi) (fun z => by rw [z, e] at hx; exact Bool.noConfusion hx)
      obtain ⟨i0, a, b, c⟩ := top_true x M ⟨i, hi', hx⟩
      refine ⟨i0, Nat.lt_succ_of_lt a, b, fun j h1 h2 => ?_⟩
      cases Nat.lt_or_ge j M with
      | inl q => exact c j h1 q
      | inr q => rw [Nat.le_antisymm (Nat.le_of_lt_succ h2) q]; exact e
    · exact ⟨M, Nat.lt_succ_self M, e, fun j h1 h2 => absurd h2 (Nat.not_lt_of_le h1)⟩

/-- **aff_chain.** -/
theorem aff_chain (k : Nat) (c : Nat → Nat → Bool) (b : Nat → Bool) (d : Nat → Nat → Bool) (N : Nat)
    (hlow : ∀ i j, i < j → j < N → Pr k c b d i j = false) (hdiag : ∀ i, i < N → Pr k c b d i i = true) : N ≤ k + 1 := by
  cases Nat.lt_or_ge (k + 1) N with
  | inr h => exact h
  | inl hN =>
    exfalso
    have hN2 : k + 2 ≤ N := hN
    let A : Nat → Nat → Bool := fun i t => cond (Nat.ble (t + 1) k) (c i t) (b i)
    obtain ⟨x, ⟨i1, hi1, hx1⟩, hz⟩ := LibAccF2Dep.dep_f2 (k + 1) A
    have hzc : ∀ t, t < k → xs (fun i => x i && c i t) (k + 2) = false := fun t ht => by
      have e := hz t (Nat.lt_succ_of_lt ht)
      have hb : Nat.ble (t + 1) k = true := Nat.ble_eq_true_of_le ht
      refine Eq.trans (xs_congr _ _ _ (fun i _ => ?_)) e
      show (x i && c i t) = (x i && cond (Nat.ble (t + 1) k) (c i t) (b i)); rw [hb]; rfl
    have hzb : xs (fun i => x i && b i) (k + 2) = false := by
      have e := hz k (Nat.lt_succ_self k)
      have hb : Nat.ble (k + 1) k = false := by
        cases q : Nat.ble (k + 1) k
        · rfl
        · exact absurd (Nat.le_of_ble_eq_true q) (Nat.not_succ_le_self k)
      refine Eq.trans (xs_congr _ _ _ (fun i _ => ?_)) e
      show (x i && b i) = (x i && cond (Nat.ble (k + 1) k) (c i k) (b i)); rw [hb]; rfl
    have hQ : ∀ j, xs (fun i => x i && Pr k c b d i j) (k + 2) = false := fun j => by
      have e1 : xs (fun i => x i && Pr k c b d i j) (k + 2) =
          bx (xs (fun i => xs (fun t => (x i && c i t) && d j t) k) (k + 2)) (xs (fun i => x i && b i) (k + 2)) := by
        rw [← xs_bx]
        refine xs_congr _ _ _ (fun i _ => ?_)
        show (x i && bx (xs (fun t => c i t && d j t) k) (b i)) = _
        rw [and_bx, and_xs]
        exact congrArg (fun z => bx z (x i && b i)) (xs_congr _ _ k (fun t _ => (and_assoc' _ _ _).symm))
      rw [e1, xs_swap, hzb]
      have e2 : xs (fun t => xs (fun i => (x i && c i t) && d j t) (k + 2)) k = false := by
        refine xs_allf _ k (fun t ht => ?_)
        show xs (fun i => (x i && c i t) && d j t) (k + 2) = false
        rw [xs_and, hzc t ht]; rfl
      rw [e2]; rfl
    obtain ⟨i0, hi0, hx0, htop⟩ := top_true x (k + 2) ⟨i1, hi1, hx1⟩
    have hlt : i0 < N := Nat.lt_of_lt_of_le hi0 hN2
    have h1 := xs_single (fun i => x i && Pr k c b d i i0) i0 (k + 2) hi0 (fun i hi hne => by
      cases Nat.lt_or_ge i i0 with
      | inl q => show (x i && Pr k c b d i i0) = false; rw [hlow i i0 q hlt]; cases x i <;> rfl
      | inr q =>
        have q2 : i0 < i := Nat.lt_of_le_of_ne q (fun z => hne z.symm)
        show (x i && Pr k c b d i i0) = false; rw [htop i q2 hi]; rfl)
    rw [hQ i0] at h1
    have h2 : (x i0 && Pr k c b d i0 i0) = true := by rw [hx0, hdiag i0 hlt]; rfl
    rw [h2] at h1
    exact Bool.noConfusion h1

end LibAccAffChain

#print axioms LibAccAffChain.and_xs
#print axioms LibAccAffChain.top_true
#print axioms LibAccAffChain.aff_chain
