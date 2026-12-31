/-
  lib/acc/AccB2SixLim.lean — T46 shared library, P vs NP cell 5' (round 1513). Why the 11-wire circuit of
  AccB2Six11 does not extend past 6 inputs: when the gates on are one large gate (depending on the first input and on
  the count t of the others only through t mod 6) plus one single-input gate per other input, and the top reads that
  number through a table of period 6, the inputs t = 0 and t = 6 (first input 0) give the same top value while the
  second count bit is 0 and 1 (six_lim). So 7 inputs need gates that fold the count mod 4 (round 1512).
    b2n, six_lim
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccB2SixLim
set_option autoImplicit false

/-- second count bit of a number -/
def b2n (m : Nat) : Bool := Nat.ble 2 (m % 4)

/-- The round-1504 circuit form (one large gate whose state depends on the first input and on the count t of the
    other inputs only through t mod 6, plus one single-input gate per other input, top reading the number of gates on
    mod 6, i.e. through a table psi of period 6) cannot compute the second count bit once t can reach 6: the inputs
    with x0 = 0 and t = 0, t = 6 give the same top value but b2 = 0 and b2 = 1. -/
theorem six_lim (big : Bool → Nat → Nat) (psi : Nat → Bool) (hp : ∀ b t, big b (t + 6) = big b t)
    (hpsi : ∀ k, psi (k + 6) = psi k) :
    ¬ (∀ t, t ≤ 6 → psi (big false t + t) = b2n t) := by
  intro h
  have h0 : psi (big false 0 + 0) = false := h 0 (Nat.zero_le 6)
  have h6 : psi (big false 6 + 6) = true := h 6 (Nat.le_refl 6)
  have e : psi (big false 6 + 6) = psi (big false 0 + 0) := by
    rw [hpsi]; show psi (big false (0 + 6)) = psi (big false 0 + 0); rw [hp]; rfl
  rw [e, h0] at h6
  exact Bool.noConfusion h6

end LibAccB2SixLim
#print axioms LibAccB2SixLim.six_lim
