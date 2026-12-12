/-
  lang/RootPick — T49 (symbols at a prime, step 1): **picking the exponent of a root of unity**, without choice.
  In a commutative ring without zero divisors and with decidable equality:
    pick, fp       fp t w k: the first j < k with t = w^j found by a decidable search (k if none)
    le_cases       j ≤ k ⇒ j = k or j + 1 ≤ k (structural, on Nat.le)
    fp_or          t = w^(fp t w k) or t differs from every w^j, j < k
    prime_ne       ℓ prime, w^ℓ = 1, w ≠ 1 ⇒ w^(d+1) ≠ 1 for d + 1 < ℓ        (inverse of d + 1 mod ℓ)
    root_pick      w^ℓ = 1, w ≠ 1, t^ℓ = 1 ⇒ t = w^(fp t w ℓ)                   (RootAll.all_roots)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lang.RootAll
import lang.OrdMul
import lang.GEval

namespace RootPick

open FTAChain ZMod Frobenius

variable {R : Type} (K : DetChain.CRing R) (dec : DecidableEq R)

/-- choose j if t = w^j was decided true, else k. -/
def pick (t w : R) (j k : Nat) : Decidable (t = pw K w j) → Nat
  | isTrue _ => j
  | isFalse _ => k

/-- the exponent found by searching j < k. -/
def fp (t w : R) : Nat → Nat
  | 0 => 0
  | k + 1 => pick K t w (fp t w k) k (dec t (pw K w (fp t w k)))

theorem le_cases : ∀ (j k : Nat), Nat.le j k → j = k ∨ Nat.le (j + 1) k
  | _, _, Nat.le.refl => Or.inl rfl
  | _, _, Nat.le.step h => Or.inr (Nat.succ_le_succ h)

/-- **the search either finds an exponent or rules out every j < k**. -/
theorem fp_or (t w : R) : ∀ k : Nat, t = pw K w (fp K dec t w k) ∨ ∀ j, j < k → t ≠ pw K w j
  | 0 => Or.inr (fun j h => absurd h (Nat.not_succ_le_zero j))
  | k + 1 => by
    show t = pw K w (pick K t w (fp K dec t w k) k (dec t (pw K w (fp K dec t w k)))) ∨ _
    match dec t (pw K w (fp K dec t w k)) with
    | isTrue h => exact Or.inl h
    | isFalse h =>
      cases fp_or t w k with
      | inl h' => exact absurd h' h
      | inr hall =>
        match dec t (pw K w k) with
        | isTrue h2 => exact Or.inl h2
        | isFalse h2 =>
          refine Or.inr (fun j hj => ?_)
          cases le_cases j k (Nat.le_of_succ_le_succ hj) with
          | inl e => rw [e]; exact h2
          | inr hlt => exact hall j hlt

/-- **a nontrivial ℓ-th root of unity has exact order ℓ** (ℓ prime). -/
theorem prime_ne (n : Nat) (hpr : ∀ d, Dv d (n + 1 + 1) → d = 1 ∨ d = n + 1 + 1) (w : R)
    (hn : pw K w (n + 1 + 1) = K.one) (hw1 : w ≠ K.one) : ∀ d, d + 1 < n + 1 + 1 → pw K w (d + 1) ≠ K.one := by
  intro d hd h
  let x : Zp (n + 1) := ⟨d + 1, hd⟩
  have hx : x ≠ (ring (n + 1)).zero := fun e => by
    have e0 : d + 1 = 0 := congrArg Subtype.val e
    exact Nat.noConfusion e0
  have hinv := inv_exists n hpr x hx
  have hv : md (n + 1) ((pw (ring (n + 1)) x n).val * (d + 1)) = 1 :=
    (congrArg Subtype.val hinv).trans (md_small (n + 1) 1 (Nat.succ_lt_succ (Nat.zero_lt_succ n)))
  apply hw1
  calc w = pw K w 1 := (K.one_mul w).symm
    _ = pw K w (md (n + 1) ((pw (ring (n + 1)) x n).val * (d + 1))) := by rw [hv]
    _ = pw K w ((pw (ring (n + 1)) x n).val * (d + 1)) := GEval.pw_md K (n + 1) w hn _
    _ = pw K w ((d + 1) * (pw (ring (n + 1)) x n).val) := by rw [nmul_comm]
    _ = pw K (pw K w (d + 1)) (pw (ring (n + 1)) x n).val := (TwoPower.pwpow K w _ _).symm
    _ = K.one := by rw [h, TwoPower.pwone]

/-- **every ℓ-th root of unity is the found power of a nontrivial one**. -/
theorem root_pick (hK : DetChain.NoZD K) (h10 : K.one ≠ K.zero) (n : Nat)
    (hpr : ∀ d, Dv d (n + 1 + 1) → d = 1 ∨ d = n + 1 + 1) (w : R)
    (hn : pw K w (n + 1 + 1) = K.one) (hw1 : w ≠ K.one) (t : R) (ht : pw K t (n + 1 + 1) = K.one) :
    t = pw K w (fp K dec t w (n + 1 + 1)) := by
  have hw : w ≠ K.zero := fun e => by
    rw [e] at hn
    apply h10
    rw [← hn]
    show K.mul (pw K K.zero (n + 1)) K.zero = K.zero
    exact DetChain.mul_zero K _
  cases fp_or K dec t w (n + 1 + 1) with
  | inl h => exact h
  | inr hall => exact absurd hall (fun hnot =>
      RootAll.all_roots K hK h10 w hw (n + 1) (prime_ne K n hpr w hn hw1) hn t ht hnot)

end RootPick

#print axioms RootPick.le_cases
#print axioms RootPick.fp_or
#print axioms RootPick.prime_ne
#print axioms RootPick.root_pick
