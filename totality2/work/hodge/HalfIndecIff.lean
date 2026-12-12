/-
  hodge/HalfIndecIff.lean — T41 cycle 860 (goal G569): the converse of HalfIndec. For the q = 2 half-twisted
  character [a, a + k, k + 2a, 2k − 4a] at m = 2k:
    k = 3a  ⇒  it splits as {a, 5a} ⊔ {4a, 2a}  (two complementary pairs, m = 6a),
    k = 4a  ⇒  it splits as {4a} ⊔ {a, 5a, 6a}  (m/2 and Triple(a), m = 8a),
  so indec = false. With HalfIndec: indecomposable ⇔ 3a ≠ k ∧ 4a ≠ k (for 0 < a, 2a < k).

  Lean 4 core plus hodge/HalfIndec, hodge/Indec4 (indec4_eq), hodge/PairBal (pair_bal), hodge/GcdHand (half_bal_even),
  hodge/Triple (triple_bal), hodge/IndecTriple (and_false').
-/
import hodge.HalfIndec

namespace HalfIndecIff
open Indecomp Indec4 PairBal GcdHand IndecTriple

theorem false_and' (b : Bool) : (false && b) = false := rfl

theorem dec3 (m' a z : Nat) (hm : m' + 1 = (a + a + a) + (a + a + a)) (ha : 0 < a)
    (hz : z + (a + a + a + a) = (a + a + a) + (a + a + a)) :
    indec (m' + 1) [a, a + (a + a + a), (a + a + a) + (a + a), z] = false := by
  have hz0 : 0 < z := by
    cases z with
    | zero => rw [Nat.zero_add] at hz; exact absurd hz (Nat.ne_of_lt (by
        rw [show a + a + a + (a + a + a) = (a + a + a + a) + (a + a) by lib_nat]
        exact Nat.lt_add_of_pos_right (Nat.lt_of_lt_of_le ha (Nat.le_add_right a a))))
    | succ z => exact Nat.succ_pos z
  have p1 : bal (m' + 1) [a + (a + a + a), z] = true :=
    pair_bal m' _ _ (by rw [hm, ← hz]; lib_nat) (Nat.lt_of_lt_of_le ha (Nat.le_add_right a _)) hz0
  have p2 : bal (m' + 1) [a, (a + a + a) + (a + a)] = true :=
    pair_bal m' _ _ (by rw [hm]; lib_nat) ha (by
      have t := Nat.le_add_left a (a + a + a + a)
      rw [show a + a + a + a + a = a + a + a + (a + a) by lib_nat] at t
      exact Nat.lt_of_lt_of_le ha t)
  rw [indec4_eq, p1, p2, show (!(true && true)) = false from rfl, false_and']
  rw [and_false', and_false', and_false', and_false']
  rfl

theorem dec4 (h0 a z : Nat) (hh : h0 + 1 = a + a + a + a) (ha : 0 < a)
    (hz : z + (a + a + a + a) = (h0 + 1) + (h0 + 1)) :
    indec ((h0 + 1) + (h0 + 1)) [a, a + (a + a + a + a), (a + a + a + a) + (a + a), z] = false := by
  have zh : z = h0 + 1 := by
    have : z + (h0 + 1) = (h0 + 1) + (h0 + 1) := by rw [hh]; exact hz.trans (by rw [hh])
    exact ThirdIndec.canc (h0 + 1) _ _ this
  have s1 : bal ((h0 + 1) + (h0 + 1)) [z] = true := by rw [zh]; exact half_bal_even (h0 + 1) (Nat.succ_pos h0)
  have t1 : bal ((h0 + 1) + (h0 + 1)) [a, a + (a + a + a + a), (a + a + a + a) + (a + a)] = true := by
    have tb := Triple.triple_bal h0 a ha (by
      rw [hh]
      have t := Nat.le_add_right (a + a) (a + a)
      rw [show a + a + (a + a) = a + a + a + a by lib_nat] at t
      exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right ha) t)
    have e1 : h0 + 1 + a = a + (a + a + a + a) := by rw [hh]; lib_nat
    have e2 : h0 + 1 + (h0 + 1) - (a + a) = (a + a + a + a) + (a + a) := by
      rw [hh]
      have : a + a + a + a + (a + a + a + a) = (a + a + a + a + (a + a)) + (a + a) := by lib_nat
      rw [this, ModHand.add_sub']
    rw [e1, e2] at tb; exact tb
  rw [indec4_eq, s1, t1, show (!(true && true)) = false from rfl, false_and']
  rw [and_false', and_false', and_false', and_false', and_false', and_false', and_false']

end HalfIndecIff

#print axioms HalfIndecIff.false_and'
#print axioms HalfIndecIff.dec3
#print axioms HalfIndecIff.dec4
