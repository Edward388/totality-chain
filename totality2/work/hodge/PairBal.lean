/-
  hodge/PairBal.lean — T41 cycle 707 (goal G420): complementary pairs are balanced, and so is every list of them,
  for every m.

  Lean 4 core plus hodge/TwistBal (all_fr_intro), hodge/APPairGen (euclid), hodge/InductiveStep (pair_m),
  hodge/BalAppend (bal_append), lib/Semi (lib_nat).
    not_dv      gcd t m = 1, 0 < x < m  ⇒  m ∤ t·x
    pair_bal    x + y = m, 0 < x, 0 < y  ⇒  [x, y] balanced
    bal_nil     [] balanced
    pairs_bal   every concatenation of complementary pairs is balanced
  The pair part of Shioda's inductive structure at character level: every product of pair classes is Hodge.
-/
import hodge.TwistBal
import hodge.InductiveStep
import hodge.BalAppend

namespace PairBal
open FTAChain Indecomp HalfGeneral APPairGen TwistBal BalAppend

theorem not_dv (m' t x : Nat) (ht : Nat.gcd t (m' + 1) = 1) (hx0 : 0 < x) (hxm : x < m' + 1) :
    ¬ Dv (m' + 1) (t * x) := by
  intro hd
  cases hd with
  | intro q hq =>
    have e := euclid t (m' + 1) (m' + 1) x ht ⟨q, by rw [hq, Nat.mul_comm]⟩ ⟨x, rfl⟩
    cases e with
    | intro k hk =>
      match k, hk with
      | 0, hk => rw [hk] at hx0; exact Nat.lt_irrefl 0 hx0
      | k + 1, hk =>
        have g : m' + 1 ≤ (m' + 1) * (k + 1) := by
          have e2 : (m' + 1) * (k + 1) = (m' + 1) * k + (m' + 1) := rfl
          rw [e2]; exact Nat.le_add_left _ _
        rw [← hk] at g
        exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hxm g)

theorem pair_bal (m' x y : Nat) (hxy : x + y = m' + 1) (hx0 : 0 < x) (hy0 : 0 < y) :
    bal (m' + 1) [x, y] = true := by
  unfold bal FermatPrime.units
  apply all_fr_intro
  intro t _ hp
  have ht : Nat.gcd t (m' + 1) = 1 := Nat.eq_of_beq_eq_true hp
  have hxm : x < m' + 1 := by rw [← hxy]; exact Nat.lt_add_of_pos_right hy0
  have pm := InductiveStep.pair_m m' t x y hxy (not_dv m' t x ht hx0 hxm)
  show Nat.beq ((t * x) % (m' + 1) + ((t * y) % (m' + 1) + 0) + ((t * x) % (m' + 1) + ((t * y) % (m' + 1) + 0)))
    (2 * (m' + 1)) = true
  generalize (t * x) % (m' + 1) = a at pm ⊢
  generalize (t * y) % (m' + 1) = b at pm ⊢
  have e : a + (b + 0) + (a + (b + 0)) = (a + b) + (a + b) := by lib_nat
  have e2 : m' + 1 + (m' + 1) = 2 * (m' + 1) := by lib_nat
  rw [e, pm, e2]; exact beq_self _

theorem bal_nil (m : Nat) : bal m [] = true := by
  unfold bal
  apply all_imp (fun _ => true) _ _ _ (all_true _)
  intro t _
  show Nat.beq (0 + 0) (0 * m) = true
  rw [Nat.zero_mul]; rfl
where
  all_true : ∀ l : List Nat, l.all (fun _ => true) = true
    | [] => rfl
    | _ :: l => all_true l

def flat : List (Nat × Nat) → List Nat
  | [] => []
  | (x, y) :: ps => [x, y] ++ flat ps

theorem pairs_bal (m' : Nat) : ∀ ps : List (Nat × Nat),
    (∀ p, p ∈ ps → p.1 + p.2 = m' + 1 ∧ 0 < p.1 ∧ 0 < p.2) → bal (m' + 1) (flat ps) = true
  | [], _ => bal_nil _
  | (x, y) :: ps, h => by
    have h0 := h (x, y) (List.Mem.head _)
    exact bal_append _ _ _ (pair_bal m' x y h0.1 h0.2.1 h0.2.2)
      (pairs_bal m' ps (fun p hp => h p (List.Mem.tail _ hp)))

end PairBal

#print axioms PairBal.not_dv
#print axioms PairBal.pair_bal
#print axioms PairBal.bal_nil
#print axioms PairBal.pairs_bal
