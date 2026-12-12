/-
  lang/LucRankEx — T43, cycle 496: the rank of apparition of a prime r in U_n(s) (in ℕ).

  IsRank t l n :⇔ r | U_n ∧ ∀ m, r | U_m ⇒ n | m      (r = l + 2 prime, U_k = (lu t k).1, s = t + 2)
    dv_mulU       r | U_a ⇒ r | U_{ka}
    rank_dvd      the least positive n with r | U_n is the rank
    rank_exists   r | U_{N+1} ⇒ a rank exists
    rank_prime    q prime, r | U_q ⇒ the rank is q   (rank 1 is impossible: U_1 = 1)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lang.LucRank
import lang.Order

namespace Cheb

open FTAChain

def IsRank (t l n : Nat) : Prop := Dv (l + 1 + 1) (lu t n).1 ∧ ∀ m, Dv (l + 1 + 1) (lu t m).1 → Dv n m

theorem dv_mulU (t l a : Nat) (hl : ∀ d, Dv d (l + 1 + 1) → d = 1 ∨ d = l + 1 + 1) (ha : Dv (l + 1 + 1) (lu t a).1) :
    ∀ k, Dv (l + 1 + 1) (lu t (k * a)).1
  | 0 => by rw [Nat.zero_mul]; exact ⟨0, (Nat.zero_mul _).symm⟩
  | k + 1 => by
    rw [Nat.succ_mul]
    exact (dv_addU t l (k * a) hl (dv_mulU t l a hl ha k) a).1 ha

theorem rank_dvd (t l d : Nat) (hl : ∀ e, Dv e (l + 1 + 1) → e = 1 ∨ e = l + 1 + 1) (hd : Dv (l + 1 + 1) (lu t (d + 1)).1)
    (hmin : ∀ ρ, 0 < ρ → ρ < d + 1 → Dv (l + 1 + 1) (lu t ρ).1 → False) : IsRank t l (d + 1) := by
  refine ⟨hd, fun m hm => ?_⟩
  obtain ⟨q, ρ, hqr, hρ⟩ := Order.divmod d m
  have hqa := dv_mulU t l (d + 1) hl hd q
  rw [hqr] at hm
  have hr := (dv_addU t l (q * (d + 1)) hl hqa ρ).2 hm
  match ρ, hr, hρ, hqr with
  | 0, _, _, hqr => exact ⟨q, hqr⟩
  | ρ + 1, hr, hρ, _ => exact absurd hr (hmin (ρ + 1) (Nat.zero_lt_succ ρ) hρ)

theorem rank_exists (t l N : Nat) (hl : ∀ e, Dv e (l + 1 + 1) → e = 1 ∨ e = l + 1 + 1) (h : Dv (l + 1 + 1) (lu t (N + 1)).1) :
    ∃ d, IsRank t l (d + 1) := by
  have search : ∀ m, (∃ d, Dv (l + 1 + 1) (lu t (d + 1)).1 ∧ ∀ ρ, 0 < ρ → ρ < d + 1 → Dv (l + 1 + 1) (lu t ρ).1 → False) ∨
      (∀ ρ, 0 < ρ → ρ < m + 1 → Dv (l + 1 + 1) (lu t ρ).1 → False) := by
    intro m
    induction m with
    | zero => exact Or.inr (fun ρ h0 h1 _ => Nat.lt_irrefl 0 (Nat.lt_of_lt_of_le h0 (Nat.le_of_lt_succ h1)))
    | succ m ih =>
      cases ih with
      | inl h => exact Or.inl h
      | inr h =>
        rcases dv_dec (l + 1) (lu t (m + 1)).1 with hm | hm
        · exact Or.inl ⟨m, hm, h⟩
        · refine Or.inr (fun ρ h0 h1 hd => ?_)
          cases Nat.lt_or_ge ρ (m + 1) with
          | inl hlt => exact h ρ h0 hlt hd
          | inr hge =>
            have e : ρ = m + 1 := Nat.le_antisymm (Nat.le_of_lt_succ h1) hge
            rw [e] at hd; exact hm hd
  cases search (N + 1) with
  | inl h' => obtain ⟨d, hd, hmin⟩ := h'; exact ⟨d, rank_dvd t l d hl hd hmin⟩
  | inr h' => exact absurd h (h' (N + 1) (Nat.zero_lt_succ N) (Nat.lt_succ_self (N + 1)))

theorem rank_prime (t l j : Nat) (hl : ∀ e, Dv e (l + 1 + 1) → e = 1 ∨ e = l + 1 + 1)
    (hq : ∀ e, Dv e (j + 1 + 1) → e = 1 ∨ e = j + 1 + 1) (h : Dv (l + 1 + 1) (lu t (j + 1 + 1)).1) : IsRank t l (j + 1 + 1) := by
  obtain ⟨d, hR⟩ := rank_exists t l (j + 1) hl h
  rcases hq _ (hR.2 _ h) with e | e
  · exfalso
    have hd0 : d = 0 := Nat.succ.inj e
    have h1 := hR.1
    rw [hd0] at h1
    exact dv_one_absurd l h1
  · rw [← e]; exact hR

end Cheb

#print axioms Cheb.dv_mulU
#print axioms Cheb.rank_dvd
#print axioms Cheb.rank_exists
#print axioms Cheb.rank_prime
