/-
  lib/acc/AccZsSplit.lean — T46 shared library, P vs NP cell 5' (round 814). **Splitting a list into zero-sum blocks
  and a short remainder.** For m > 0 and per-element values in k coordinates, every list l splits into blocks bs and a
  remainder Q with len Q < m^k, every block nonempty of length at most m^k with all coordinate sums divisible by m,
  and lsum l = (sum over blocks of lsum) + lsum Q in every coordinate (zs_split; repeated AccZsList.zs_list by fuel).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccZsList
namespace LibAccZsSplit
set_option autoImplicit false
open LibAccZsList (len lsum zs_list)

variable {β : Type}

def ssum (val : β → Nat → Nat) (j : Nat) : List (List β) → Nat
  | [] => 0
  | B :: bs => lsum val j B + ssum val j bs

theorem pow_pos' (m : Nat) (hm : 0 < m) : ∀ k, 0 < m ^ k
  | 0 => Nat.succ_pos 0
  | k + 1 => by
    show 0 < m ^ k * m
    exact Nat.mul_lt_mul_of_lt_of_le (pow_pos' m hm k) (Nat.le_refl m) hm |> fun h => by
      rw [Nat.zero_mul] at h; exact h

def good (m k : Nat) (val : β → Nat → Nat) (B : List β) : Prop :=
  0 < len B ∧ len B ≤ m ^ k ∧ ∀ j, j < k → m ∣ lsum val j B

/-- **Zero-sum blocks plus a short remainder.** -/
theorem zs_split (m k : Nat) (hm : 0 < m) (val : β → Nat → Nat) : ∀ (fuel : Nat) (l : List β), len l ≤ fuel →
    ∃ (bs : List (List β)) (Q : List β), len Q < m ^ k ∧ (∀ B, B ∈ bs → good m k val B) ∧
      ∀ j, lsum val j l = ssum val j bs + lsum val j Q
  | 0, l, h => ⟨[], l, Nat.lt_of_le_of_lt h (pow_pos' m hm k), (fun _ hB => by cases hB),
      fun j => (Nat.zero_add _).symm⟩
  | fuel + 1, l, h =>
    match Nat.lt_or_ge (len l) (m ^ k) with
    | Or.inl hl => ⟨[], l, hl, (fun _ hB => by cases hB), fun j => (Nat.zero_add _).symm⟩
    | Or.inr hl => by
      obtain ⟨B, rest, hB0, hBm, hlen, hsum, hdiv⟩ := zs_list m k hm val l hl
      have hr : len rest ≤ fuel := by
        have e : len B + len rest ≤ fuel + 1 := by rw [← hlen]; exact h
        have e2 : 1 + len rest ≤ len B + len rest := Nat.add_le_add_right hB0 _
        have e3 : 1 + len rest ≤ fuel + 1 := Nat.le_trans e2 e
        rw [Nat.add_comm 1] at e3
        exact Nat.le_of_succ_le_succ e3
      obtain ⟨bs, Q, hQ, hgood, hs⟩ := zs_split m k hm val fuel rest hr
      refine ⟨B :: bs, Q, hQ, ?_, ?_⟩
      · intro C hC
        cases hC with
        | head => exact ⟨hB0, hBm, hdiv⟩
        | tail _ hC' => exact hgood C hC'
      · intro j
        show lsum val j l = lsum val j B + ssum val j bs + lsum val j Q
        rw [hsum j, hs j, Nat.add_assoc]

end LibAccZsSplit

#print axioms LibAccZsSplit.ssum
#print axioms LibAccZsSplit.pow_pos'
#print axioms LibAccZsSplit.good
#print axioms LibAccZsSplit.zs_split
