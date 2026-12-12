/-
  hodge/NegBal.lean — T41 cycle 716 (goal G429): the complement map x ↦ m − x preserves balance, every m.

  Lean 4 core plus hodge/PairReduce (PairBal.not_dv, InductiveStep.pair_m, BalAppend.add_cancel),
  hodge/TwistBal (all_fr_elim, all_fr_intro), hodge/GcdHand (sub_add'), hodge/APPairIrrGen (length_map').
    tsum_neg   unit t, 0 < x < m on c:  T_t(c) + T_t(m − c) = |c|·m
    neg_bal    c balanced  ⇒  m − c balanced
  The complex-conjugate character: its Hodge type is swapped (p, q) ↦ (q, p) and balance is kept.
-/
import hodge.PairReduce

namespace NegBal
open FTAChain Indecomp HalfGeneral APPairGen TwistBal BalAppend PairBal ModHand GcdHand APPairIrrGen

def neg (M : Nat) (c : List Nat) : List Nat := c.map (fun x => M - x)

theorem tsum_neg (m' t : Nat) (ht : Nat.gcd t (m' + 1) = 1) :
    ∀ c : List Nat, (∀ x, x ∈ c → 0 < x ∧ x < m' + 1) →
      tsum (m' + 1) t c + tsum (m' + 1) t (neg (m' + 1) c) = c.length * (m' + 1)
  | [], _ => by show 0 + 0 = 0 * (m' + 1); rw [Nat.zero_mul]
  | x :: c, h => by
    have hx := h x (List.Mem.head _)
    have ih := tsum_neg m' t ht c (fun y hy => h y (List.Mem.tail _ hy))
    have hs : x + (m' + 1 - x) = m' + 1 := by
      rw [Nat.add_comm]; exact sub_add' x (m' + 1) (Nat.le_of_lt hx.2)
    have pm := InductiveStep.pair_m m' t x (m' + 1 - x) hs (not_dv m' t x ht hx.1 hx.2)
    show (t * x) % (m' + 1) + tsum (m' + 1) t c
        + ((t * (m' + 1 - x)) % (m' + 1) + tsum (m' + 1) t (neg (m' + 1) c)) = (c.length + 1) * (m' + 1)
    generalize (t * x) % (m' + 1) = p at pm ⊢
    generalize (t * (m' + 1 - x)) % (m' + 1) = q at pm ⊢
    generalize tsum (m' + 1) t c = a at ih ⊢
    generalize tsum (m' + 1) t (neg (m' + 1) c) = b at ih ⊢
    have e : p + a + (q + b) = (p + q) + (a + b) := by lib_nat
    have e2 : (c.length + 1) * (m' + 1) = c.length * (m' + 1) + (m' + 1) := by lib_nat
    rw [e, pm, ih, e2, Nat.add_comm]

theorem neg_bal (m' : Nat) (c : List Nat) (hc : ∀ x, x ∈ c → 0 < x ∧ x < m' + 1)
    (hb : bal (m' + 1) c = true) : bal (m' + 1) (neg (m' + 1) c) = true := by
  unfold bal FermatPrime.units at *
  apply all_fr_intro
  intro t ht hp
  have h := Nat.eq_of_beq_eq_true (all_fr_elim _ _ (m' + 1) hb t ht hp)
  have hs := tsum_neg m' t (Nat.eq_of_beq_eq_true hp) c hc
  show Nat.beq (tsum (m' + 1) t (neg (m' + 1) c) + tsum (m' + 1) t (neg (m' + 1) c))
    ((neg (m' + 1) c).length * (m' + 1)) = true
  have hl : (neg (m' + 1) c).length = c.length := length_map' _ c
  rw [hl]
  rw [← h] at hs
  have e := add_cancel _ _ _ hs
  rw [e, h]
  exact beq_self _

end NegBal

#print axioms NegBal.tsum_neg
#print axioms NegBal.neg_bal
