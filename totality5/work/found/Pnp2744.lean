/-
  T330 piece 2744. found/Pnp2744 -- W53s attack (a') symmetric depth 2, step S1: the parity of a binomial
  coefficient is periodic in the top argument. For j < 2^e, cb (w + 2^e) j = cb w j (cb_per), from the Lucas cases
  of Pnp2595 by induction on e. With step S2 (the same for binomials mod 3 and 3^e) this gives the period bound of
  Pago (arXiv:2604.04760, Lemma 3.3; original checked) for symmetric depth-2 MOD_6 circuits: if every bottom gate
  reads at most s inputs, the circuit value is a function of the Hamming weight with period dividing 2^e 3^f for
  2^e, 3^f > s, which AND cannot have once 2^e 3^f <= n.
    * half_lt, pow_dbl, cb_per.
  CIC dependence: none.
-/
import found.Pnp2595
import lib.Semi
namespace Found.Pnp2744
set_option autoImplicit false
open Found.Pnp2595 (cb)

theorem half_lt (c d P : Nat) (h : 2 * c + d < 2 * P) : c < P := by
  cases Nat.lt_or_ge c P with
  | inl h1 => exact h1
  | inr h1 =>
    have h2 : 2 * P ≤ 2 * c + d := Nat.le_trans (Nat.mul_le_mul_left 2 h1) (Nat.le_add_right _ _)
    exact absurd (Nat.lt_of_lt_of_le h h2) (Nat.lt_irrefl _)

theorem pow_dbl (e : Nat) : 2 ^ (e + 1) = 2 * 2 ^ e := by
  rw [Nat.pow_succ, Nat.mul_comm]

theorem two_add (a P d : Nat) : 2 * a + d + 2 * P = 2 * (a + P) + d := by
  lib_nat

/-- **Parity of a binomial coefficient is periodic in the top argument.** -/
theorem cb_per : forall (e w j : Nat), j < 2 ^ e -> cb (w + 2 ^ e) j = cb w j
  | 0, w, j, h => by
    cases j with
    | zero => rw [Found.Pnp2595.cb_zero, Found.Pnp2595.cb_zero]
    | succ j => exact absurd (Nat.lt_of_succ_lt_succ h) (Nat.not_lt_zero j)
  | e + 1, w, j, h => by
    rw [pow_dbl] at h
    rw [pow_dbl]
    cases Found.Pnp2595.par_split w with
    | inl hw =>
      obtain ⟨a, ha⟩ := hw
      cases Found.Pnp2595.par_split j with
      | inl hj =>
        obtain ⟨c, hc⟩ := hj
        have hc' : c < 2 ^ e := half_lt c 0 (2 ^ e) (by rw [<- hc]; exact h)
        have e1 : w + 2 * 2 ^ e = 2 * (a + 2 ^ e) + 0 := by rw [ha]; exact two_add a (2 ^ e) 0
        rw [e1, ha, hc]
        show cb (2 * (a + 2 ^ e)) (2 * c) = cb (2 * a) (2 * c)
        rw [Found.Pnp2595.luc00, Found.Pnp2595.luc00, cb_per e a c hc']
      | inr hj =>
        obtain ⟨c, hc⟩ := hj
        have e1 : w + 2 * 2 ^ e = 2 * (a + 2 ^ e) + 0 := by rw [ha]; exact two_add a (2 ^ e) 0
        rw [e1, ha, hc]
        show cb (2 * (a + 2 ^ e)) (2 * c + 1) = cb (2 * a) (2 * c + 1)
        rw [Found.Pnp2595.luc01, Found.Pnp2595.luc01]
    | inr hw =>
      obtain ⟨a, ha⟩ := hw
      have e1 : w + 2 * 2 ^ e = 2 * (a + 2 ^ e) + 1 := by rw [ha]; exact two_add a (2 ^ e) 1
      cases Found.Pnp2595.par_split j with
      | inl hj =>
        obtain ⟨c, hc⟩ := hj
        have hc' : c < 2 ^ e := half_lt c 0 (2 ^ e) (by rw [<- hc]; exact h)
        rw [e1, ha, hc, Found.Pnp2595.luc10, Found.Pnp2595.luc10, cb_per e a c hc']
      | inr hj =>
        obtain ⟨c, hc⟩ := hj
        have hc' : c < 2 ^ e := half_lt c 1 (2 ^ e) (by rw [<- hc]; exact h)
        rw [e1, ha, hc, Found.Pnp2595.luc11, Found.Pnp2595.luc11, cb_per e a c hc']

end Found.Pnp2744

#print axioms Found.Pnp2744.half_lt
#print axioms Found.Pnp2744.pow_dbl
#print axioms Found.Pnp2744.two_add
#print axioms Found.Pnp2744.cb_per
