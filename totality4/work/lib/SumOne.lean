/-
  lib/SumOne.lean — T46 shared library: a finite sum with a single nonzero term, and the coboundary of the indicator
  of a face (agent1 SC S4c, top cohomology of a pseudomanifold).
    sum_one        f i = 0 for i < n, i ≠ i0 (as Nat.beq i i0 = false), i0 < n ⇒ Σ_(i<n) f i = f i0
    cob_ind_face   lbeq (del σ i0) F = true, lbeq (del σ i) F = false for the other i < n + 1
                   ⇒ δ_n(1_F)(σ) = (−1)^(i0)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SphereFund

namespace LibSumOne
open DetChain LibRing LibSum SimpCup SimpCob LibSphereFund

variable {R : Type} (K : CRing R)

theorem nat_beq_true : ∀ {a b : Nat}, Nat.beq a b = true → a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => nomatch h
  | _ + 1, 0, h => nomatch h
  | a + 1, b + 1, h => congrArg Nat.succ (nat_beq_true (a := a) (b := b) h)

theorem sum_one (f : Nat → R) (i0 : Nat) : ∀ n, i0 < n → (∀ i, i < n → Nat.beq i i0 = false → f i = K.zero) →
    sum (toSemi K) f (rng n) = f i0
  | 0, h, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, h, hf => by
    have e : sum (toSemi K) f (rng (n + 1)) = K.add (sum (toSemi K) f (rng n)) (f n) := sum_rng_succ (toSemi K) f n
    rw [e]
    cases hb : Nat.beq n i0 with
    | true =>
      have hn : n = i0 := nat_beq_true hb
      have z : sum (toSemi K) f (rng n) = K.zero :=
        (sum_ext_lt K f (fun _ => K.zero) n (fun i hi => hf i (Nat.lt_succ_of_lt hi) (by
          cases hc : Nat.beq i i0 with
          | false => rfl
          | true => exact absurd (hn ▸ nat_beq_true hc) (Nat.ne_of_lt hi)))).trans (sum_zero (toSemi K) (rng n))
      rw [z, hn]; lib_ring
    | false =>
      have hlt : i0 < n := by
        cases Nat.lt_or_ge i0 n with
        | inl h' => exact h'
        | inr h' =>
          have h3 : i0 = n := Nat.le_antisymm (Nat.le_of_lt_succ h) h'
          rw [h3, nat_beq_refl] at hb; exact nomatch hb
      rw [sum_one f i0 n hlt (fun i hi hne => hf i (Nat.lt_succ_of_lt hi) hne), hf n (Nat.lt_succ_self n) hb]; lib_ring

/-- **Coboundary of a face indicator.** -/
theorem cob_ind_face (n i0 : Nat) (F σ : List Nat) (hi0 : i0 < n + 1) (h1 : lbeq (del σ i0) F = true)
    (h0 : ∀ i, i < n + 1 → Nat.beq i i0 = false → lbeq (del σ i) F = false) :
    cob K n (ind K F) σ = sg K i0 := by
  show sum (toSemi K) (fun i => K.mul (sg K i) (cond (lbeq (del σ i) F) K.one K.zero)) (rng (n + 1)) = sg K i0
  rw [sum_one K _ i0 (n + 1) hi0 (fun i hi hne => by rw [h0 i hi hne]; show K.mul (sg K i) K.zero = K.zero; lib_ring), h1]
  show K.mul (sg K i0) K.one = sg K i0; lib_ring

end LibSumOne

#print axioms LibSumOne.nat_beq_true
#print axioms LibSumOne.sum_one
#print axioms LibSumOne.cob_ind_face
