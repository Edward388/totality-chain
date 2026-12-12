/-
  hodge/ConjTwist.lean — T41 cycle 1440 (goal G828 — done): complex conjugation is the Galois twist by −1.
  For m = m' + 1 and 0 < x < m:
    neg_one_mul   ⟨(m − 1)·x⟩_m = m − x
    conj_twist    twist by m − 1 = (m − c_i)_i  for entries in (0, m)
  so the conjugation lemmas (ComplBal, ComplInv, TwistCompl) are the t = −1 case of the Galois action.

  Lean 4 core plus hodge/ModHand (add_mul_mod', mod_lt'), hodge/GcdHand (sub_add'), hodge/PairsSplit (inR),
  hodge/GaloisOrbit (twist).
-/
import hodge.PairsSplit
import hodge.GaloisOrbit

namespace ConjTwist
open PairsSplit

theorem neg_one_mul (m' x : Nat) (hx0 : 0 < x) (hxm : x < m' + 1) : (m' * x) % (m' + 1) = m' + 1 - x := by
  cases x with
  | zero => exact absurd hx0 (Nat.lt_irrefl 0)
  | succ k =>
    have hk : k ≤ m' := Nat.le_of_succ_le_succ (Nat.le_of_lt hxm)
    rw [Nat.succ_sub_succ]
    have e := GcdHand.sub_add' k m' hk
    generalize m' - k = r at e ⊢
    rw [← e]
    have h1 : (r + k) * (k + 1) = r + k * (r + k + 1) := by lib_nat
    rw [h1, ModHand.add_mul_mod' r (r + k + 1) (Nat.succ_pos _) k]
    exact ModHand.mod_lt' r (r + k + 1) (Nat.lt_succ_of_le (Nat.le_add_right r k))

theorem conj_twist (m' : Nat) : ∀ c : List Nat, c.all (inR (m' + 1)) = true →
    GaloisOrbit.twist (m' + 1) m' c = c.map (fun x => m' + 1 - x)
  | [], _ => rfl
  | x :: c, hr => by
    have hr' : (inR (m' + 1) x && c.all (inR (m' + 1))) = true := hr
    have hx0 : 0 < x := Nat.le_of_ble_eq_true (andL (andL hr'))
    have hxm : x < m' + 1 := Nat.le_of_ble_eq_true (andR (andL hr'))
    show (m' * x) % (m' + 1) :: GaloisOrbit.twist (m' + 1) m' c = (m' + 1 - x) :: c.map (fun x => m' + 1 - x)
    rw [neg_one_mul m' x hx0 hxm, conj_twist m' c (andR hr')]

end ConjTwist

#print axioms ConjTwist.neg_one_mul
#print axioms ConjTwist.conj_twist
