/-
  hodge/InductiveStep.lean — T41 cycle 67: one step of Shioda's inductive structure, at the character
  level, for every m.

  Lean 4 core plus hodge/FermatGens (tsum), ESChain (rem_eq_mod), QRChain, lib/Semi (lib_nat).
  For a unit t (m ∤ t·x when m ∤ x) and pieces A, B with connecting characters c, s (c + s = m, m ∤ t·c):
    pair_m        ⟨tc⟩ + ⟨ts⟩ = m
    tsum_append   tsum(A ++ B) = tsum A + tsum B
    step_hodge    2·tsum(c :: A) = (|A|+1)m  and  2·tsum(s :: B) = (|B|+1)m  ⇒  2·tsum(A ++ B) = (|A|+|B|)m
  i.e. if (A, c) is a Hodge character of X^r and (B, s) of X^s, then A ⊔ B is Hodge on X^{r+s}: the
  combinatorial half of Shioda's inductive structure (the cycle-theoretic half: the rational map
  X^r × X^s ⇢ X^{r+s} carries algebraic cycles to algebraic cycles — cited).
-/
import hodge.FermatGens
import ESChain
import lib.Semi

namespace InductiveStep
open FTAChain FrobChain QRChain ESChain FermatGens

theorem tsum_append (m t : Nat) : ∀ A B : List Nat, tsum m t (A ++ B) = tsum m t A + tsum m t B
  | [], B => by show tsum m t B = 0 + tsum m t B; rw [Nat.zero_add]
  | a :: A, B => by
    show (t * a) % m + tsum m t (A ++ B) = ((t * a) % m + tsum m t A) + tsum m t B
    rw [tsum_append m t A B, Nat.add_assoc]

theorem pair_m (m' t c s : Nat) (hcs : c + s = m' + 1)
    (hc : ¬ Dv (m' + 1) (t * c)) :
    (t * c) % (m' + 1) + (t * s) % (m' + 1) = m' + 1 := by
  rw [← rem_eq_mod, ← rem_eq_mod]
  have hx := rem_lt' m' (t * c)
  have hy := rem_lt' m' (t * s)
  have z : rem (m' + 1) (rem (m' + 1) (t * c) + rem (m' + 1) (t * s)) = 0 := by
    rw [rem_add_congr2 m' _ (t * c) _ (t * s) (rem_idem m' _) (rem_idem m' _)]
    apply rem_zero_of_dv
    exact ⟨t, by rw [← nleft_distrib, hcs, nmul_comm]⟩
  have hx0 : rem (m' + 1) (t * c) ≠ 0 := fun e => hc (dv_of_rem_zero _ _ e)
  cases dv_of_rem_zero _ _ z with
  | intro q hq =>
    match q, hq with
    | 0, hq =>
      rw [Nat.zero_mul] at hq
      exact absurd (Nat.eq_zero_of_add_eq_zero_right hq) hx0
    | 1, hq => rw [hq, Nat.one_mul]
    | q + 2, hq =>
      have l : rem (m' + 1) (t * c) + rem (m' + 1) (t * s) < (m' + 1) + (m' + 1) := Nat.add_lt_add hx hy
      have g : (m' + 1) + (m' + 1) ≤ (q + 2) * (m' + 1) := by
        have e : (q + 2) * (m' + 1) = q * (m' + 1) + ((m' + 1) + (m' + 1)) := by lib_nat
        rw [e]; exact Nat.le_add_left _ _
      rw [hq] at l
      exact absurd (Nat.lt_of_lt_of_le l g) (Nat.lt_irrefl _)

/-- **Inductive step at character level.** -/
theorem step_hodge (m' t c s : Nat) (A B : List Nat) (hcs : c + s = m' + 1)
    (hc : ¬ Dv (m' + 1) (t * c))
    (hA : tsum (m' + 1) t (c :: A) + tsum (m' + 1) t (c :: A) = (A.length + 1) * (m' + 1))
    (hB : tsum (m' + 1) t (s :: B) + tsum (m' + 1) t (s :: B) = (B.length + 1) * (m' + 1)) :
    tsum (m' + 1) t (A ++ B) + tsum (m' + 1) t (A ++ B) = (A.length + B.length) * (m' + 1) := by
  have pm := pair_m m' t c s hcs hc
  rw [tsum_append]
  have hA' : tsum (m' + 1) t (c :: A) = (t * c) % (m' + 1) + tsum (m' + 1) t A := rfl
  have hB' : tsum (m' + 1) t (s :: B) = (t * s) % (m' + 1) + tsum (m' + 1) t B := rfl
  rw [hA'] at hA; rw [hB'] at hB
  revert hA hB pm
  generalize (t * c) % (m' + 1) = x
  generalize (t * s) % (m' + 1) = y
  generalize tsum (m' + 1) t A = a
  generalize tsum (m' + 1) t B = b
  generalize A.length = la
  generalize B.length = lb
  generalize m' + 1 = M
  intro hA hB pm
  -- (a+b)+(a+b) + (M + M) = (la+lb) M + (M + M)
  apply add_left_cancel' (M + M)
  have e1 : (M + M) + ((a + b) + (a + b)) = ((x + a) + (x + a)) + ((y + b) + (y + b)) := by
    rw [← pm]; lib_nat
  rw [e1, hA, hB]; lib_nat

end InductiveStep

#print axioms InductiveStep.tsum_append
#print axioms InductiveStep.pair_m
#print axioms InductiveStep.step_hodge
