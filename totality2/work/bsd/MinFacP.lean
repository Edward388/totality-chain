/-
  bsd/MinFacP.lean — BSD goal BB-1q-5b-1 (the prime-power recursion of a_n): the least-divisor search
  Open.BSDF.minFac of the fixed statement (stmt/bsdf/Curve) returns, for n >= 2, a divisor of n that is >= 2 and
  below which n has no divisor >= 2; such a divisor is a prime. So every step of the recursion anAux that defines
  the Dirichlet coefficients a_n of L(E, s) splits off a prime power.
    LeastDiv n r     r | n, 2 <= r, and no e with 2 <= e < r divides n
    aux_spec         the search from d with enough fuel ends at the least divisor
    minfac_least     LeastDiv n (minFac n) for n >= 2
    prime_of_least   a least divisor is prime (lib/PrimePow.Prime)
    minfac_prime     minFac n is prime and divides n, for n >= 2
  Lean 4 core plus stmt/bsdf/Curve, bsd/ModLink, lib/PrimePow. Proofs by hand.
-/
import stmt.bsdf.Curve
import bsd.ModLink
import lib.PrimePow

namespace MinFacP
open Open.BSDF

/-- r is the least divisor >= 2 of n. -/
def LeastDiv (n r : Nat) : Prop := r ∣ n ∧ 2 ≤ r ∧ ∀ e, 2 ≤ e → e < r → ¬ e ∣ n

theorem pos_of_two {d : Nat} (h : 2 ≤ d) : 0 < d := Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt (Nat.lt_succ_self 0)) h

theorem dvd_refl' (n : Nat) : n ∣ n := ⟨1, (Nat.mul_one n).symm⟩

theorem dvd_trans' {a b c : Nat} (h1 : a ∣ b) (h2 : b ∣ c) : a ∣ c := by
  obtain ⟨x, hx⟩ := h1
  obtain ⟨y, hy⟩ := h2
  exact ⟨x * y, by rw [hy, hx]; lib_nat⟩

theorem step_eq (n f d k : Nat) (h : n % d = k + 1) : minFacAux n (f + 1) d = minFacAux n f (d + 1) := by
  show (if n % d = 0 then d else minFacAux n f (d + 1)) = minFacAux n f (d + 1)
  rw [h]
  rfl

theorem stop_eq (n f d : Nat) (h : n % d = 0) : minFacAux n (f + 1) d = d := by
  show (if n % d = 0 then d else minFacAux n f (d + 1)) = d
  rw [h]
  rfl

/-- **The search ends at the least divisor.** -/
theorem aux_spec (n : Nat) : ∀ (f d : Nat), 2 ≤ d → (∀ e, 2 ≤ e → e < d → ¬ e ∣ n) → d ≤ n → n < d + f →
    LeastDiv n (minFacAux n f d)
  | 0, d, _, _, hdn, hf => absurd (Nat.lt_of_le_of_lt hdn hf) (Nat.lt_irrefl d)
  | f + 1, d, h2, hlow, hdn, hf => by
    have hd0 : 0 < d := pos_of_two h2
    cases hm : n % d with
    | zero =>
      rw [stop_eq n f d hm]
      exact ⟨ModLink.dvd_of_mod d hd0 n hm, h2, hlow⟩
    | succ k =>
      rw [step_eq n f d k hm]
      have hnd : ¬ d ∣ n := fun hdv => Nat.noConfusion ((ModLink.mod_of_dvd d hd0 n hdv).symm.trans hm)
      have hlt : d < n := by
        cases Nat.lt_or_ge d n with
        | inl h => exact h
        | inr h =>
          have e : d = n := Nat.le_antisymm hdn h
          exact absurd (e ▸ dvd_refl' n) hnd
      refine aux_spec n f (d + 1) (Nat.le_succ_of_le h2) ?_ hlt ?_
      · intro e he hed
        cases Nat.lt_or_ge e d with
        | inl h => exact hlow e he h
        | inr h =>
          have e2 : e = d := Nat.le_antisymm (Nat.le_of_lt_succ hed) h
          rw [e2]
          exact hnd
      · rw [Nat.succ_add]
        rw [Nat.add_succ] at hf
        exact hf

theorem two_lt (n : Nat) : n < 2 + n := by
  rw [Nat.add_comm]
  exact Nat.lt_succ_of_lt (Nat.lt_succ_self n)

/-- **minFac n is the least divisor >= 2, for n >= 2.** -/
theorem minfac_least (n : Nat) (hn : 2 ≤ n) : LeastDiv n (minFac n) :=
  aux_spec n n 2 (Nat.le_refl 2) (fun _ he h2 => absurd (Nat.lt_of_le_of_lt he h2) (Nat.lt_irrefl 2)) hn (two_lt n)

theorem le_of_dvd' {d r : Nat} (hr : 0 < r) (h : d ∣ r) : d ≤ r := by
  obtain ⟨c, hc⟩ := h
  cases c with
  | zero =>
    rw [hc] at hr
    exact absurd hr (Nat.lt_irrefl 0)
  | succ c =>
    rw [hc]
    show d ≤ d * c + d
    exact Nat.le_add_left d (d * c)

/-- **A least divisor is prime.** -/
theorem prime_of_least (n r : Nat) (h : LeastDiv n r) : LibPrimePow.Prime r := by
  obtain ⟨hrn, h2, hlow⟩ := h
  refine ⟨Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) h2, ?_⟩
  intro d hd
  have hdn : d ∣ n := dvd_trans' hd hrn
  cases d with
  | zero =>
    obtain ⟨c, hc⟩ := hd
    rw [Nat.zero_mul] at hc
    rw [hc] at h2
    exact absurd h2 (Nat.not_succ_le_zero 1)
  | succ d =>
    cases d with
    | zero => exact Or.inl rfl
    | succ d =>
      have hle : d + 2 ≤ r := le_of_dvd' (pos_of_two h2) hd
      cases Nat.lt_or_ge (d + 2) r with
      | inl hl => exact absurd hdn (hlow (d + 2) (Nat.le_add_left 2 d) hl)
      | inr hg => exact Or.inr (Nat.le_antisymm hle hg)

/-- **minFac n is a prime dividing n, for n >= 2.** -/
theorem minfac_prime (n : Nat) (hn : 2 ≤ n) : LibPrimePow.Prime (minFac n) ∧ minFac n ∣ n :=
  ⟨prime_of_least n _ (minfac_least n hn), (minfac_least n hn).1⟩

end MinFacP

#print axioms MinFacP.LeastDiv
#print axioms MinFacP.pos_of_two
#print axioms MinFacP.dvd_refl'
#print axioms MinFacP.dvd_trans'
#print axioms MinFacP.step_eq
#print axioms MinFacP.stop_eq
#print axioms MinFacP.aux_spec
#print axioms MinFacP.two_lt
#print axioms MinFacP.minfac_least
#print axioms MinFacP.le_of_dvd'
#print axioms MinFacP.prime_of_least
#print axioms MinFacP.minfac_prime
