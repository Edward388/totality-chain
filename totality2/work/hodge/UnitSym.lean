/-
  hodge/UnitSym.lean — T41 cycle 720 (goal G434): the balance conditions for t and m − t are equivalent, so only
  the units t < m/2 need checking, every m.

  Lean 4 core plus hodge/NegBal (PairBal.not_dv, InductiveStep.pair_m, BalAppend.add_cancel), lib/Semi (lib_nat).
    tsum_sym   unit t, 0 < x < m on c:  T_t(c) + T_{m−t}(c) = |c|·m
    unit_sym   2T_t(c) = |c|m  ⇔  2T_{m−t}(c) = |c|m
-/
import hodge.NegBal

namespace UnitSym
open FTAChain Indecomp HalfGeneral BalAppend PairBal GcdHand

theorem tsum_sym (m' t : Nat) (ht : Nat.gcd t (m' + 1) = 1) (htm : t < m' + 1) :
    ∀ c : List Nat, (∀ x, x ∈ c → 0 < x ∧ x < m' + 1) →
      tsum (m' + 1) t c + tsum (m' + 1) (m' + 1 - t) c = c.length * (m' + 1)
  | [], _ => by show 0 + 0 = 0 * (m' + 1); rw [Nat.zero_mul]
  | x :: c, h => by
    have hx := h x (List.Mem.head _)
    have ih := tsum_sym m' t ht htm c (fun y hy => h y (List.Mem.tail _ hy))
    have hs : t + (m' + 1 - t) = m' + 1 := by
      rw [Nat.add_comm]; exact sub_add' t (m' + 1) (Nat.le_of_lt htm)
    have nd : ¬ Dv (m' + 1) (x * t) := by
      rw [Nat.mul_comm]; exact not_dv m' t x ht hx.1 hx.2
    have pm := InductiveStep.pair_m m' x t (m' + 1 - t) hs nd
    rw [Nat.mul_comm x t, Nat.mul_comm x (m' + 1 - t)] at pm
    show (t * x) % (m' + 1) + tsum (m' + 1) t c
        + (((m' + 1 - t) * x) % (m' + 1) + tsum (m' + 1) (m' + 1 - t) c) = (c.length + 1) * (m' + 1)
    generalize (t * x) % (m' + 1) = p at pm ⊢
    generalize ((m' + 1 - t) * x) % (m' + 1) = q at pm ⊢
    generalize tsum (m' + 1) t c = a at ih ⊢
    generalize tsum (m' + 1) (m' + 1 - t) c = b at ih ⊢
    have e : p + a + (q + b) = (p + q) + (a + b) := by lib_nat
    have e2 : (c.length + 1) * (m' + 1) = c.length * (m' + 1) + (m' + 1) := by lib_nat
    rw [e, pm, ih, e2, Nat.add_comm]

theorem unit_sym (m' t : Nat) (ht : Nat.gcd t (m' + 1) = 1) (htm : t < m' + 1) (c : List Nat)
    (hc : ∀ x, x ∈ c → 0 < x ∧ x < m' + 1) :
    tsum (m' + 1) t c + tsum (m' + 1) t c = c.length * (m' + 1) ↔
      tsum (m' + 1) (m' + 1 - t) c + tsum (m' + 1) (m' + 1 - t) c = c.length * (m' + 1) := by
  have hs := tsum_sym m' t ht htm c hc
  constructor
  · intro h
    rw [← h] at hs
    have e := add_cancel _ _ _ hs
    rw [e]; exact h
  · intro h
    rw [← h, Nat.add_comm] at hs
    have e := add_cancel _ _ _ hs
    rw [e]; exact h

end UnitSym

#print axioms UnitSym.tsum_sym
#print axioms UnitSym.unit_sym
