/-
  bsd/SqTest.lean — T39 goal G853b (tool for the large Heegner points): a non-square test whose soundness is proved
  and does not depend on the bisection fuel. root k is the bisection square root of DescentCert.isqrtGo with fuel 4096
  (enough for k < 2^4095); nsq k checks r² < k < (r + 1)² for r = root k, and nsq_sound shows that then no s has
  s·s = k, whatever root returned. Lean 4 core.
    andL, andR, nsqW_sound, nsq_sound, sanity
-/
import bsd.DescentCert

namespace SqTest

/-- bisection square root with fuel 4096 -/
def root (k : Nat) : Nat := DescentCert.isqrtGo k 4096 0 (k + 1)

/-- r is a witness that k is not a square: r² < k < (r + 1)² -/
def nsqW (r k : Nat) : Bool := Nat.blt (r * r) k && Nat.blt k ((r + 1) * (r + 1))

/-- certified non-square test -/
def nsq (k : Nat) : Bool := nsqW (root k) k

theorem andL : ∀ a b : Bool, (a && b) = true → a = true
  | true, _, _ => rfl
  | false, _, h => nomatch h

theorem andR : ∀ a b : Bool, (a && b) = true → b = true
  | true, _, h => h
  | false, _, h => nomatch h

/-- **a witness r with r² < k < (r + 1)² excludes every square root.** -/
theorem nsqW_sound (r k : Nat) (h : nsqW r k = true) (s : Nat) : s * s ≠ k := by
  have l1 : r * r < k := Nat.le_of_ble_eq_true (andL _ _ h)
  have l2 : k < (r + 1) * (r + 1) := Nat.le_of_ble_eq_true (andR _ _ h)
  intro e
  cases Nat.lt_or_ge r s with
  | inl hrs =>
    have m : (r + 1) * (r + 1) ≤ s * s := Nat.mul_le_mul hrs hrs
    rw [e] at m
    exact Nat.lt_irrefl k (Nat.lt_of_lt_of_le l2 m)
  | inr hsr =>
    have m : s * s ≤ r * r := Nat.mul_le_mul hsr hsr
    rw [e] at m
    exact Nat.lt_irrefl k (Nat.lt_of_le_of_lt m l1)

/-- **nsq k = true ⇒ k is not a square.** -/
theorem nsq_sound (k : Nat) (h : nsq k = true) (s : Nat) : s * s ≠ k := nsqW_sound (root k) k h s

set_option maxRecDepth 100000 in
/-- a 400-bit test (beyond the fuel 256 of DescentCert.isSqN): (2^200 + 1)² + 1 is not a square, (2^200 + 1)² is -/
theorem sanity : nsq ((2 ^ 200 + 1) * (2 ^ 200 + 1) + 1) = true ∧ nsq ((2 ^ 200 + 1) * (2 ^ 200 + 1)) = false :=
  ⟨rfl, rfl⟩

end SqTest

#print axioms SqTest.andL
#print axioms SqTest.andR
#print axioms SqTest.nsqW_sound
#print axioms SqTest.nsq_sound
#print axioms SqTest.sanity
