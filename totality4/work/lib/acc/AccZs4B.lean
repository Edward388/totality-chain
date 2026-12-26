/-
  lib/acc/AccZs4B.lean — T46 shared library, P vs NP cell 5' (round 1354, zs4_hard quadratic ladder Q1).
  blocks: cut the inputs into m consecutive segments of length L = 10 B + 1; by AccDavLin.dav_lin each segment i has a
  nonempty set Y i (local indices k < L, global index i L + k) whose vectors sum to 0 mod 6 in every coordinate b < B,
  and a chosen member o i. The choice is built by induction on m (no choice principle). sumG_sumN: the Bool-indexed
  sums of AccDavCover are the sums used by AccZs4Q.
    blocks, sumG_sumN
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccZs4Q
import lib.acc.AccDavLin
import lib.acc.AccTB6Z
namespace LibAccZs4B
set_option autoImplicit false
open LibMod (md)
open LibAccCoverB (sumN)
open LibAccDavCover (anyT sumG)
open LibAccZs4Q (beq_ne beq_self)

/-- **Zero-sum blocks in consecutive segments.** -/
theorem blocks (B : Nat) (g : Nat → Nat → Nat) : ∀ m : Nat, ∃ (Y : Nat → Nat → Bool) (o : Nat → Nat), ∀ i, i < m →
    o i < 10 * B + 1 ∧ Y i (o i) = true ∧
    ∀ b, b < B → md 6 (sumG (fun k => g (i * (10 * B + 1) + k)) (Y i) b (10 * B + 1)) = 0
  | 0 => ⟨fun _ _ => false, fun _ => 0, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | m + 1 => by
    obtain ⟨Y, o, h⟩ := blocks B g m
    obtain ⟨x, hx1, hx0⟩ := LibAccDavLin.dav_lin (10 * B + 1) B (fun k => g (m * (10 * B + 1) + k)) (Nat.le_refl _)
    obtain ⟨q, hq, hxq⟩ := LibAccTB6Z.anyT_t x _ hx1
    refine ⟨fun i => cond (Nat.beq i m) x (Y i), fun i => cond (Nat.beq i m) q (o i), fun i hi => ?_⟩
    dsimp only
    match Nat.lt_or_ge i m with
    | .inl l =>
      have e : Nat.beq i m = false := beq_ne i m (fun q => Nat.lt_irrefl i (q ▸ l))
      rw [e]
      exact h i l
    | .inr g' =>
      have ei : i = m := Nat.le_antisymm (Nat.le_of_lt_succ hi) g'
      rw [ei, beq_self]
      exact ⟨hq, hxq, fun b hb => LibAccTB6Z.allZ6_t _ B hx0 b hb⟩

/-- Bool-indexed sums as weighted sums. -/
theorem sumG_sumN (g : Nat → Nat → Nat) (x : Nat → Bool) (b : Nat) : ∀ n,
    sumG g x b n = sumN (fun k => cond (x k) 1 0 * g k b) n
  | 0 => rfl
  | n + 1 => by
    show sumG g x b n + cond (x n) (g n b) 0 = sumN (fun k => cond (x k) 1 0 * g k b) n + cond (x n) 1 0 * g n b
    rw [sumG_sumN g x b n]
    cases x n
    · show _ + 0 = _ + 0 * g n b
      rw [Nat.zero_mul]
    · show _ + g n b = _ + 1 * g n b
      rw [Nat.one_mul]

end LibAccZs4B

#print axioms LibAccZs4B.blocks
#print axioms LibAccZs4B.sumG_sumN
