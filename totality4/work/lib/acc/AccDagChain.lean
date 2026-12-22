import lib.acc.AccFormCeil
import lib.acc.AccDagFan
/-
  lib/acc/AccDagChain.lean — T46 shared library, P vs NP cell 5' (round 367, wall W60: tightness of the linear bound).
  MOD_5 has a MOD_6 circuit (AccDagFan model) with n + 1 gates: counter gate k reads input k and gate k − 1 and keeps
  (count of x_0 … x_k) mod 5 — the sum c + x_k ≤ 5 < 6 is exact mod 6 — and the output gate tests the last counter
  for 0 (chain_ok, mod5_chain). With AccSignDag.dag_lin (n < 48 (s + 1)) the gate count of MOD_6 circuits for MOD_5
  is Theta(n).
    zero, lsum_lo, lsum_unit, cnt, out, chainC, vec_stable, vec_keep, chain_val, chain_ok, mod5_chain
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccDagChain
open LibMod
open LibAccMod2Affine (sw)
open LibAccLayer (lsum)
open LibAccDagFan (DG gk vecD ComputesDag)
open LibAccFormCeil (unit sw_unit)

def zero : Nat → Nat := fun _ => 0

theorem lsum_lo (j : Nat) (b : Nat → Nat) : ∀ k, k ≤ j → lsum (unit j) b k = 0
  | 0, _ => rfl
  | k + 1, h => by
    show lsum (unit j) b k + cond (Nat.beq k j) 1 0 * b k = 0
    rw [lsum_lo j b k (Nat.le_of_succ_le h), LibAccMod2Affine.beq_ne (Nat.ne_of_lt (Nat.lt_of_succ_le h))]
    show 0 + 0 * b k = 0
    rw [Nat.zero_mul]

theorem lsum_unit (j : Nat) (b : Nat → Nat) : ∀ k, j < k → lsum (unit j) b k = b j
  | 0, h => absurd h (Nat.not_lt_zero j)
  | k + 1, h => by
    show lsum (unit j) b k + cond (Nat.beq k j) 1 0 * b k = b j
    match Nat.lt_or_ge j k with
    | .inl l =>
      rw [lsum_unit j b k l, LibAccMod2Affine.beq_ne (Nat.ne_of_gt l)]
      show b j + 0 * b k = b j
      rw [Nat.zero_mul, Nat.add_zero]
    | .inr l =>
      have e : j = k := Nat.le_antisymm (Nat.le_of_lt_succ h) l
      rw [lsum_lo j b k (Nat.le_of_eq e.symm), e, beq_self]
      show 0 + 1 * b k = b k
      rw [Nat.one_mul, Nat.zero_add]

/-- counter gates. -/
def cnt : Nat → DG
  | 0 => (unit 0, zero, fun r => md 5 r)
  | k + 1 => (unit (k + 1), unit k, fun r => md 5 r)

/-- output gate after m + 1 counters. -/
def out (m : Nat) : DG := (zero, unit m, fun r => cond (Nat.beq (md 5 r) 0) 1 0)

def chainC (m : Nat) (k : Nat) : DG := cond (Nat.ble k m) (cnt k) (out m)

theorem vec_stable (n : Nat) (x : Nat → Bool) (C : Nat → DG) (k i : Nat) (h : i < k) :
    vecD n x C (k + 1) i = vecD n x C k i := by
  show cond (Nat.beq i k) _ (vecD n x C k i) = vecD n x C k i
  rw [LibAccMod2Affine.beq_ne (Nat.ne_of_lt h)]; rfl

theorem vec_keep (n : Nat) (x : Nat → Bool) (C : Nat → DG) (i : Nat) : ∀ d, vecD n x C (i + 1 + d) i = vecD n x C (i + 1) i
  | 0 => rfl
  | d + 1 => by
    rw [show i + 1 + (d + 1) = (i + 1 + d) + 1 by lib_nat, vec_stable n x C _ i (Nat.lt_of_lt_of_le (Nat.lt_succ_self i) (Nat.le_add_right (i + 1) d)), vec_keep n x C i d]

theorem sw_last (x : Nat → Bool) (k : Nat) : sw (fun _ => 1) x (k + 1) = sw (fun _ => 1) x k + cond (x k) 1 0 := rfl

theorem small (b : Bool) (c : Nat) (hc : c < 5) : cond b 1 0 + c < 6 := by
  cases b
  · exact Nat.lt_of_lt_of_le (show 0 + c < 5 by rw [Nat.zero_add]; exact hc) (by decide)
  · show 1 + c < 6
    rw [Nat.add_comm]; exact Nat.succ_lt_succ hc

/-- **Counter k holds the count of x_0 … x_k mod 5.** -/
theorem chain_val (m : Nat) (x : Nat → Bool) : ∀ k, k ≤ m →
    vecD (m + 1) x (chainC m) (k + 1) k = md 5 (sw (fun _ => 1) x (k + 1))
  | 0, _ => by
    show cond (Nat.beq 0 0) (gk (m + 1) x (chainC m 0) 0 (vecD (m + 1) x (chainC m) 0)) (vecD (m + 1) x (chainC m) 0 0) = _
    rw [beq_self]
    show (chainC m 0).2.2 (md 6 (sw (chainC m 0).1 x (m + 1) + lsum (chainC m 0).2.1 _ 0)) = _
    rw [show chainC m 0 = cnt 0 by show cond (Nat.ble 0 m) _ _ = _; rw [Nat.ble_eq_true_of_le (Nat.zero_le m)]; rfl]
    show md 5 (md 6 (sw (unit 0) x (m + 1) + 0)) = md 5 (0 + cond (x 0) 1 0)
    rw [sw_unit x 0 (m + 1) (Nat.succ_pos m), Nat.add_zero, Nat.zero_add,
      md_of_lt (by decide : 0 < 6) (show cond (x 0) 1 0 < 6 by cases x 0 <;> decide)]
  | k + 1, h => by
    have ih := chain_val m x k (Nat.le_of_succ_le h)
    show cond (Nat.beq (k + 1) (k + 1)) (gk (m + 1) x (chainC m (k + 1)) (k + 1) (vecD (m + 1) x (chainC m) (k + 1)))
      (vecD (m + 1) x (chainC m) (k + 1) (k + 1)) = _
    rw [beq_self]
    show (chainC m (k + 1)).2.2 (md 6 (sw (chainC m (k + 1)).1 x (m + 1)
      + lsum (chainC m (k + 1)).2.1 (vecD (m + 1) x (chainC m) (k + 1)) (k + 1))) = _
    rw [show chainC m (k + 1) = cnt (k + 1) by show cond (Nat.ble (k + 1) m) _ _ = _; rw [Nat.ble_eq_true_of_le h]; rfl]
    show md 5 (md 6 (sw (unit (k + 1)) x (m + 1) + lsum (unit k) (vecD (m + 1) x (chainC m) (k + 1)) (k + 1))) = _
    rw [sw_unit x (k + 1) (m + 1) (Nat.succ_lt_succ h), lsum_unit k _ (k + 1) (Nat.lt_succ_self k), ih,
      md_of_lt (by decide : 0 < 6) (small _ _ (md_lt (by decide) _)), md_add_r (by decide : 0 < 5), sw_last x (k + 1),
      Nat.add_comm]

/-- **The chain computes MOD_5.** -/
theorem chain_ok (m : Nat) : ComputesDag (m + 1) (chainC m) (m + 2) (m + 1) := by
  intro x
  show cond (Nat.beq (m + 1) (m + 1)) (gk (m + 1) x (chainC m (m + 1)) (m + 1) (vecD (m + 1) x (chainC m) (m + 1)))
    (vecD (m + 1) x (chainC m) (m + 1) (m + 1)) = _
  rw [beq_self]
  have hc : chainC m (m + 1) = out m := by
    show cond (Nat.ble (m + 1) m) _ _ = _
    cases q : Nat.ble (m + 1) m
    · rfl
    · exact absurd (Nat.le_of_ble_eq_true q) (Nat.not_succ_le_self m)
  rw [hc]
  show cond (Nat.beq (md 5 (md 6 (sw zero x (m + 1) + lsum (unit m) (vecD (m + 1) x (chainC m) (m + 1)) (m + 1)))) 0) 1 0 = _
  rw [show sw zero x (m + 1) = 0 from LibAccBlocks.sw_zero x (m + 1), Nat.zero_add,
    lsum_unit m _ (m + 1) (Nat.lt_succ_self m), chain_val m x m (Nat.le_refl m),
    md_of_lt (by decide : 0 < 6) (Nat.lt_trans (md_lt (by decide : 0 < 5) _) (by decide)), md_md (by decide : 0 < 5)]

/-- **MOD_5 on n = m + 1 bits has a MOD_6 circuit with n + 1 gates.** -/
theorem mod5_chain (m : Nat) : ∃ C : Nat → DG, ComputesDag (m + 1) C (m + 2) (m + 1) := ⟨chainC m, chain_ok m⟩

end LibAccDagChain

#print axioms LibAccDagChain.lsum_lo
#print axioms LibAccDagChain.lsum_unit
#print axioms LibAccDagChain.vec_stable
#print axioms LibAccDagChain.vec_keep
#print axioms LibAccDagChain.sw_last
#print axioms LibAccDagChain.small
#print axioms LibAccDagChain.chain_val
#print axioms LibAccDagChain.chain_ok
#print axioms LibAccDagChain.mod5_chain
