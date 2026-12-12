/-
  lang/DLogF — T49 (general ℓ), cycle 829: **the discrete logarithm as a function** (DLog proves only existence):
    dlogF      search g^k = a for k = k0, …, k0 + n − 1
    dlogF_spec a hit in the window ⇒ g^(dlogF) = a and dlogF < k0 + n
    dlog       dlog a = dlogF (p − 1) 0;   a ≠ 0 ⇒ g^(dlog a) = a, dlog a < p − 1     (DLog.every_unit)
    dlog_pw    k < p − 1 ⇒ dlog (g^k) = k                                          (DLog.pw_inj, RootAll.tri)
  So χ(a) = ζ^(dlog a) is an honest function on 𝔽_p^×.
  Lean 4 core only, proofs by hand (lib_nat), no axioms.
-/
import lang.DLog
import lang.RootAll
import lib.Semi

namespace DLogF

open FTAChain ZMod YMChain FiniteRecChain Frobenius

variable (J : Nat)

def dlogF (g a : Zp (J + 1)) : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, k => if pw (ring (J + 1)) g k = a then k else dlogF g a n (k + 1)

theorem succ_le_of_ne (k i : Nat) (h : Nat.le k i) (hne : i ≠ k) : Nat.le (k + 1) i := by
  cases h with
  | refl => exact absurd rfl hne
  | step h' => exact Nat.succ_le_succ h'

theorem dlogF_spec (g a : Zp (J + 1)) : ∀ n k, (∃ i, k ≤ i ∧ i < k + n ∧ pw (ring (J + 1)) g i = a) →
    pw (ring (J + 1)) g (dlogF J g a n k) = a ∧ dlogF J g a n k < k + n
  | 0, k, ⟨i, h1, h2, _⟩ => absurd (Nat.lt_of_le_of_lt h1 h2) (Nat.lt_irrefl k)
  | n + 1, k, ⟨i, h1, h2, h3⟩ => by
    by_cases h : pw (ring (J + 1)) g k = a
    · have e : dlogF J g a (n + 1) k = k := by
        show (if pw (ring (J + 1)) g k = a then k else dlogF J g a n (k + 1)) = k
        rw [ite_pos' _ _ h]
      rw [e]
      exact ⟨h, Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (Nat.succ_le_succ (Nat.le_add_right k n))⟩
    · have e : dlogF J g a (n + 1) k = dlogF J g a n (k + 1) := by
        show (if pw (ring (J + 1)) g k = a then k else dlogF J g a n (k + 1)) = _
        rw [ite_neg' _ _ h]
      rw [e]
      have hi : k + 1 ≤ i := succ_le_of_ne k i h1 (fun hik => h (hik ▸ h3))
      have hi2 : i < k + 1 + n := by
        rw [show k + 1 + n = k + (n + 1) by lib_nat]; exact h2
      obtain ⟨r1, r2⟩ := dlogF_spec g a n (k + 1) ⟨i, hi, hi2, h3⟩
      exact ⟨r1, by rw [show k + (n + 1) = k + 1 + n by lib_nat]; exact r2⟩

/-- the discrete logarithm base g. -/
def dlog (g a : Zp (J + 1)) : Nat := dlogF J g a (J + 1) 0

theorem dlog_spec (hpr : ∀ d, Dv d (J + 1 + 1) → d = 1 ∨ d = J + 1 + 1) (g : Zp (J + 1)) (hg : OrdMul.Ord (ring (J + 1)) g (J + 1))
    (a : Zp (J + 1)) (ha : a ≠ (ring (J + 1)).zero) :
    pw (ring (J + 1)) g (dlog J g a) = a ∧ dlog J g a < J + 1 := by
  obtain ⟨k, hk, e⟩ := DLog.mem_pows J g a (J + 1) (DLog.every_unit J hpr g hg a ha)
  have r := dlogF_spec J g a (J + 1) 0 ⟨k, Nat.zero_le k, by rw [Nat.zero_add]; exact hk, e.symm⟩
  rw [Nat.zero_add] at r
  exact r

theorem dlog_pw (hpr : ∀ d, Dv d (J + 1 + 1) → d = 1 ∨ d = J + 1 + 1) (g : Zp (J + 1)) (hg : OrdMul.Ord (ring (J + 1)) g (J + 1))
    (hg0 : g ≠ (ring (J + 1)).zero) (k : Nat) (hk : k < J + 1) : dlog J g (pw (ring (J + 1)) g k) = k := by
  have hne : pw (ring (J + 1)) g k ≠ (ring (J + 1)).zero := DLog.pw_ne_zero J hpr g hg0 k
  obtain ⟨e, hd⟩ := dlog_spec J hpr g hg _ hne
  match RootAll.tri (dlog J g (pw (ring (J + 1)) g k)) k with
  | Or.inl h => exact h
  | Or.inr (Or.inl h) => exact absurd e (DLog.pw_inj J hpr g hg _ k h hk)
  | Or.inr (Or.inr h) => exact absurd e.symm (DLog.pw_inj J hpr g hg k _ h hd)

end DLogF

#print axioms DLogF.succ_le_of_ne
#print axioms DLogF.dlogF_spec
#print axioms DLogF.dlog_spec
#print axioms DLogF.dlog_pw
