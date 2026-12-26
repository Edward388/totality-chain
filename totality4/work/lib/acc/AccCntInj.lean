/-
  lib/acc/AccCntInj.lean — T46 shared library, P vs NP cell 5' (round 707). **Counting along an injective map.**
  If f maps [0, n) injectively into [0, N), the number of p < n with Q (f p) is at most the number of j < N with
  Q j (cX_inj). Removing one point t < N from a predicate lowers its count by ind (Q t) (cX_del).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccHashAvg
namespace LibAccCntInj
set_option autoImplicit false
open LibAccDep2Sep (gsum gsum_congr)
open LibAccHashCnt (ind)
open LibAccHashAvg (cX)

def del (Q : Nat → Bool) (t : Nat) : Nat → Bool := fun j => Q j && !(Nat.beq j t)

theorem beq_lt (j t : Nat) (h : j < t) : Nat.beq j t = false := by
  cases hb : Nat.beq j t with
  | false => rfl
  | true => exact absurd (LibMod.beq_true hb) (Nat.ne_of_lt h)

theorem cX_del_below (Q : Nat → Bool) (t : Nat) : ∀ N, N ≤ t → cX (del Q t) N = cX Q N
  | 0, _ => rfl
  | N + 1, h => by
    show cX (del Q t) N + ind (Q N && !(Nat.beq N t)) = cX Q N + ind (Q N)
    rw [cX_del_below Q t N (Nat.le_of_succ_le h), beq_lt N t h, Bool.not_false, Bool.and_true]

/-- **Removing one point.** -/
theorem cX_del (Q : Nat → Bool) (t : Nat) : ∀ N, t < N → cX (del Q t) N + ind (Q t) = cX Q N
  | 0, h => absurd h (Nat.not_lt_zero t)
  | N + 1, h => by
    show cX (del Q t) N + ind (Q N && !(Nat.beq N t)) + ind (Q t) = cX Q N + ind (Q N)
    cases Nat.lt_or_ge t N with
    | inl hl =>
      have hb : Nat.beq N t = false := by
        cases hb : Nat.beq N t with
        | false => rfl
        | true => exact absurd (LibMod.beq_true hb).symm (Nat.ne_of_lt hl)
      rw [hb, Bool.not_false, Bool.and_true, ← cX_del Q t N hl]
      generalize cX (del Q t) N = A; generalize ind (Q N) = B; generalize ind (Q t) = C; lib_nat
    | inr hg =>
      have e : t = N := Nat.le_antisymm (Nat.le_of_lt_succ h) hg
      rw [e, LibMod.beq_self, Bool.not_true, Bool.and_false, cX_del_below Q N N (Nat.le_refl N)]
      show cX Q N + 0 + ind (Q N) = cX Q N + ind (Q N)
      rw [Nat.add_zero]

/-- **Counting along an injective map.** -/
theorem cX_inj (f : Nat → Nat) (N : Nat) : ∀ (n : Nat) (Q : Nat → Bool), (∀ p, p < n → f p < N) →
    (∀ p q, p < n → q < n → f p = f q → p = q) → cX (fun p => Q (f p)) n ≤ cX Q N
  | 0, _, _, _ => Nat.zero_le _
  | n + 1, Q, hf, hi => by
    show cX (fun p => Q (f p)) n + ind (Q (f n)) ≤ cX Q N
    have hn : f n < N := hf n (Nat.lt_succ_self n)
    have e : cX (fun p => Q (f p)) n = cX (fun p => del Q (f n) (f p)) n := by
      apply gsum_congr
      intro p hp
      show ind (Q (f p)) = ind (Q (f p) && !(Nat.beq (f p) (f n)))
      have hb : Nat.beq (f p) (f n) = false := by
        cases hb : Nat.beq (f p) (f n) with
        | false => rfl
        | true =>
          have := hi p n (Nat.lt_trans hp (Nat.lt_succ_self n)) (Nat.lt_succ_self n) (LibMod.beq_true hb)
          exact absurd this (Nat.ne_of_lt hp)
      rw [hb, Bool.not_false, Bool.and_true]
    rw [e, ← cX_del Q (f n) N hn]
    exact Nat.add_le_add_right (cX_inj f N n (del Q (f n)) (fun p hp => hf p (Nat.lt_trans hp (Nat.lt_succ_self n)))
      (fun p q hp hq => hi p q (Nat.lt_trans hp (Nat.lt_succ_self n)) (Nat.lt_trans hq (Nat.lt_succ_self n)))) _

end LibAccCntInj

#print axioms LibAccCntInj.del
#print axioms LibAccCntInj.beq_lt
#print axioms LibAccCntInj.cX_del_below
#print axioms LibAccCntInj.cX_del
#print axioms LibAccCntInj.cX_inj
