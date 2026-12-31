/-
  lib/Divisors.lean — T46 shared library, cycle 181: divisor list (computation + specification).

    divsUpTo n k     divisors of n among [1..k] (checked remainder LibVal.qr)
    divs n           divsUpTo n n
    mem_divs, divs_of   d ∈ divs n ↔ (1 ≤ d ∧ d ∣ n)   (divs_of needs n > 0)
    test: divs 12 = [1, 2, 3, 4, 6, 12] (decide)
  Lean 4 core only, no axioms.
-/
import lib.Valuation
import lib.ListLemmas

namespace LibDivs
open LibMod LibVal

def divsUpTo (n : Nat) : Nat → List Nat
  | 0 => []
  | k + 1 => divsUpTo n k ++ cond (Nat.beq (qr (k + 1) n).2 0) [k + 1] []

def divs (n : Nat) : List Nat := divsUpTo n n

theorem mem_divsUpTo {n d : Nat} : ∀ {k}, d ∈ divsUpTo n k → 1 ≤ d ∧ d ≤ k ∧ d ∣ n
  | 0, h => nomatch h
  | k + 1, h => by
    cases LibList.mem_append_or h with
    | inl h1 => have ⟨a, b, c⟩ := mem_divsUpTo h1; exact ⟨a, Nat.le_succ_of_le b, c⟩
    | inr h2 =>
      cases hb : Nat.beq (qr (k + 1) n).2 0
      · rw [hb] at h2; exact nomatch h2
      · rw [hb] at h2
        have e := LibList.mem_singleton h2
        rw [e]
        have hp : 0 < k + 1 := Nat.succ_le_succ (Nat.zero_le k)
        refine ⟨hp, Nat.le_refl _, dvd_of_md_zero ?_⟩
        rw [← (qr_spec hp n).2]; exact beq_true hb

theorem divsUpTo_of {n d : Nat} : ∀ {k}, 1 ≤ d → d ≤ k → d ∣ n → d ∈ divsUpTo n k
  | 0, h1, h2, _ => absurd (Nat.le_trans h1 h2) (by decide)
  | k + 1, h1, h2, h3 => by
    cases Nat.lt_or_eq_of_le h2 with
    | inl hl => exact LibList.mem_append_l _ (divsUpTo_of h1 (Nat.le_of_lt_succ hl) h3)
    | inr he =>
      rw [he] at h3 ⊢
      have hp : 0 < k + 1 := Nat.succ_le_succ (Nat.zero_le k)
      have hz : (qr (k + 1) n).2 = 0 := by rw [(qr_spec hp n).2]; exact md_zero_of_dvd hp h3
      show k + 1 ∈ divsUpTo n k ++ cond (Nat.beq (qr (k + 1) n).2 0) [k + 1] []
      rw [hz]
      exact LibList.mem_append_r _ (List.Mem.head _)

theorem mem_divs {n d : Nat} : d ∈ divs n → 1 ≤ d ∧ d ∣ n := fun h =>
  let ⟨a, _, c⟩ := mem_divsUpTo h; ⟨a, c⟩

theorem divs_of {n d : Nat} (hn : 0 < n) (h1 : 1 ≤ d) (hd : d ∣ n) : d ∈ divs n :=
  divsUpTo_of h1 (LibOrd.le_of_dvd' hn hd) hd

example : divs 12 = [1, 2, 3, 4, 6, 12] := by decide

end LibDivs

#print axioms LibDivs.mem_divs
#print axioms LibDivs.divs_of

#print axioms LibDivs.mem_divsUpTo
#print axioms LibDivs.divsUpTo_of
