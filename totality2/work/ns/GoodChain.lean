/-
  ns/GoodChain.lean — T37 (goal G859c2-s3b, sixth piece): the window chain with window starts chosen step by step
  among "good" steps, without a sequence of starts given in advance (no choice: the chain is an existence statement
  proved by induction on the number of windows).
    good_chain        if from every good step m some good step m' ∈ (m, m + n] has d_{m'} ≤ c·d_m + σ, then from a
                      good m₀, for every K there is a good s with m₀ + K ≤ s ≤ m₀ + K·n and
                      d_s ≤ c^K d_{m₀} + σ·Σ_{j<K} c^j
    good_chain_win    the same with the window form of ns/WindowAt (ν^{n_k} d_{m + n_k} ≤ u^{n_k}(d_m + s₀),
                      1 ≤ n_k ≤ n), c = (u ν⁻¹)^n, σ = c·s₀ (ns/VarChain.var_step)
  The good steps are meant to be those of ns/GoodStep (gaps ≤ L), with the local window hypotheses as the
  remaining (main-problem) condition.
  Lean 4 core plus ns/WindowChain, ns/VarChain.
-/
import ns.WindowChain
import ns.VarChain

namespace GoodChain
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge EnstGronwall WindowChain BadCount

section Ring
variable {R : Type} (K : CRing R) (O : OrdR K)

theorem chain_le (n m0 k s s' : Nat) (hs : s ≤ m0 + k * n) (hs' : s' ≤ s + n) : s' ≤ m0 + (k + 1) * n := by
  have e : m0 + (k + 1) * n = m0 + k * n + n := by
    rw [Nat.succ_mul, Nat.add_assoc]
  rw [e]
  exact Nat.le_trans hs' (Nat.add_le_add_right hs n)

/-- **The chain over good window starts.** -/
theorem good_chain (good : Nat → Prop) (d : Nat → R) (c σ : R) (n : Nat) (hc : O.nn c)
    (hstep : ∀ m, good m → ∃ m', m < m' ∧ m' ≤ m + n ∧ good m' ∧
      Le K O.toCone (d m') (K.add (K.mul c (d m)) σ))
    (m0 : Nat) (g0 : good m0) :
    ∀ K' : Nat, ∃ s, m0 + K' ≤ s ∧ s ≤ m0 + K' * n ∧ good s ∧
      Le K O.toCone (d s) (K.add (K.mul (pwr K c K') (d m0)) (K.mul σ (sumN K (pwr K c) K')))
  | 0 => ⟨m0, Nat.le_refl _, by rw [Nat.zero_mul]; exact Nat.le_refl _, g0,
      ⟨K.zero, O.nn_zero, by show K.add (d m0) K.zero = K.add (K.mul K.one (d m0)) (K.mul σ K.zero); lib_ring⟩⟩
  | k + 1 => by
    obtain ⟨s, hs1, hs2, gs, hb⟩ := good_chain good d c σ n hc hstep m0 g0 k
    obtain ⟨s', hlt, hle, gs', hb'⟩ := hstep s gs
    refine ⟨s', Nat.succ_le_of_lt (Nat.lt_of_le_of_lt hs1 hlt), chain_le n m0 k s s' hs2 hle, gs', ?_⟩
    have m := le_mul_nn K O.toCone c _ _ hc hb
    have t := le_trans' K O.toCone _ _ _ hb' (le_add' K O.toCone _ _ _ _ m (le_refl' K O.toCone σ))
    refine le_trans' K O.toCone _ _ _ t ⟨K.zero, O.nn_zero, ?_⟩
    show K.add (K.add (K.mul c (K.add (K.mul (pwr K c k) (d m0)) (K.mul σ (sumN K (pwr K c) k)))) σ) K.zero
      = K.add (K.mul (K.mul c (pwr K c k)) (d m0)) (K.mul σ (sumN K (pwr K c) (k + 1)))
    rw [← geom_shift K c k]; lib_ring

/-- **The chain over good window starts, window form.** -/
theorem good_chain_win (good : Nat → Prop) (d : Nat → R) (ν iν u s0 : R) (n : Nat) (hνi : K.mul ν iν = K.one)
    (hiν : O.nn iν) (hc1 : Le K O.toCone K.one (K.mul u iν)) (hd : ∀ m, O.nn (d m)) (hs0 : O.nn s0)
    (hwin : ∀ m, good m → ∃ nk, 0 < nk ∧ nk ≤ n ∧ good (m + nk) ∧
      Le K O.toCone (K.mul (pwr K ν nk) (d (m + nk))) (K.mul (pwr K u nk) (K.add (d m) s0)))
    (m0 : Nat) (g0 : good m0) :
    ∀ K' : Nat, ∃ s, m0 + K' ≤ s ∧ s ≤ m0 + K' * n ∧ good s ∧
      Le K O.toCone (d s) (K.add (K.mul (pwr K (pwr K (K.mul u iν) n) K') (d m0))
        (K.mul (K.mul (pwr K (K.mul u iν) n) s0) (sumN K (pwr K (pwr K (K.mul u iν) n)) K'))) := by
  have hc : O.nn (pwr K (K.mul u iν) n) := by
    obtain ⟨e, he, ee⟩ := PowOne.one_le_pwr K O (K.mul u iν) hc1 n
    rw [← ee]; exact O.nn_add _ _ (RatModel.nn_one' K O.toCone) he
  refine good_chain K O good d (pwr K (K.mul u iν) n) (K.mul (pwr K (K.mul u iν) n) s0) n hc (fun m gm => ?_) m0 g0
  obtain ⟨nk, hpos, hnk, gk, hb⟩ := hwin m gm
  refine ⟨m + nk, Nat.lt_add_of_pos_right hpos, Nat.add_le_add_left hnk m, gk, ?_⟩
  have v := VarChain.var_step K O ν iν u s0 (d (m + nk)) (d m) n nk hνi hiν hc1 hnk (hd m) hs0 hb
  refine le_trans' K O.toCone _ _ _ v (le_of_eq'' K O.toCone _ _ ?_)
  lib_ring

end Ring

end GoodChain

#print axioms GoodChain.chain_le
#print axioms GoodChain.good_chain
#print axioms GoodChain.good_chain_win
