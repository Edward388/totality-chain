/-
  lib/acc/AccWires32Sq.lean — T46 shared library, P vs NP cell 5' (round 751). **Explicit form of the n^(3/2) wire
  bound.** For every XOR of MOD_6 count gates computing the second count bit on n = 2 (c + 1) inputs with W wires, and
  t >= 5 with t * t <= c + 1 < (t + 1) * (t + 1) (t = floor of sqrt (n / 2)): (c + 1) * c * c <= 36 * W * W
  (wires32_sq), i.e. W >= (n / 2)^(3/2) / 6 up to lower-order terms. Derived from AccPeel.wires32.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccPeel
namespace LibAccWires32Sq
set_option autoImplicit false
open LibAccDep2Sep (gsum)
open LibAccSubXor (cntB)
open LibAccSubXorTop (xsF b2f)
open LibAccMod3Gates (sz)
open LibAccGateMerge (gF)
open LibAccPeel (wires32 add_le_cancel)

theorem mul_le_cancel (k X Y : Nat) (h : (k + 1) * X ≤ (k + 1) * Y) : X ≤ Y := by
  cases Nat.lt_or_ge Y X with
  | inr g => exact g
  | inl l =>
    exfalso
    have a : (k + 1) * (Y + 1) ≤ (k + 1) * Y := Nat.le_trans (Nat.mul_le_mul_left (k + 1) l) h
    have e : (k + 1) * (Y + 1) = (k + 1) + (k + 1) * Y := by lib_nat
    rw [e] at a
    have b : (k + 1) + (k + 1) * Y ≤ 0 + (k + 1) * Y := by rw [Nat.zero_add]; exact a
    exact Nat.not_succ_le_zero k (add_le_cancel _ _ _ b)

theorem sq4 (t : Nat) (ht : 5 ≤ t) : (t + 1) * (t + 1) ≤ 4 * (t * t) := by
  obtain ⟨s, hs⟩ := Nat.le.dest ht
  rw [← hs]
  have e : 4 * ((5 + s) * (5 + s)) = (5 + s + 1) * (5 + s + 1) + (3 * s * s + 28 * s + 64) := by lib_nat
  rw [e]; exact Nat.le_add_right _ _

theorem t5 (t : Nat) (ht : 5 ≤ t) : t + 5 ≤ 2 * t := by
  have e : 2 * t = t + t := by lib_nat
  rw [e]; exact Nat.add_le_add_left ht t

/-- **Explicit n^(3/2) bound.** -/
theorem wires32_sq (n r c t : Nat) (hn : n = (c + 1) + (c + 1)) (ht : 5 ≤ t) (hlo : t * t ≤ c + 1)
    (hhi : c + 1 < (t + 1) * (t + 1)) (S : Nat → Nat → Bool) (fm : Nat → Nat)
    (hfm : ∀ g, g < r → fm g < 64) (hC : ∀ y : Nat → Bool, xsF (gF n S fm) r y = b2f (cntB y n)) :
    (c + 1) * c * c ≤ 36 * (gsum (fun g => sz (S g) n) r * gsum (fun g => sz (S g) n) r) := by
  have w := wires32 n r t (c + 1) (c + 1) (Nat.le_trans (by decide : 4 ≤ 5) ht) hn S fm hfm hC
  generalize gsum (fun g => sz (S g) n) r = W at w ⊢
  cases w with
  | inl h1 =>
    -- (c+1) t <= 3 W
    have sq := Nat.mul_le_mul h1 h1
    have b4 : c + 1 ≤ 4 * (t * t) := Nat.le_trans (Nat.le_of_lt hhi) (sq4 t ht)
    have p : (c + 1) * (c + 1) * (c + 1) ≤ (c + 1) * (c + 1) * (4 * (t * t)) := Nat.mul_le_mul_left _ b4
    have e1 : (c + 1) * (c + 1) * (4 * (t * t)) = 4 * ((c + 1) * t * ((c + 1) * t)) := by lib_nat
    have e2 : 3 * W * (3 * W) = 9 * (W * W) := by lib_nat
    rw [e1] at p
    rw [e2] at sq
    have q : (c + 1) * c * c ≤ (c + 1) * (c + 1) * (c + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.le_succ c)) (Nat.le_succ c)
    have e3 : 4 * (9 * (W * W)) = 36 * (W * W) := by lib_nat
    rw [← e3]
    exact Nat.le_trans q (Nat.le_trans p (Nat.mul_le_mul_left 4 sq))
  | inr h2 =>
    -- (c+1)^2 <= (c+1) + (t+5) W  ==>  c (c+1) <= 2 t W
    have e : (c + 1) * (c + 1) = c * (c + 1) + (c + 1) := by lib_nat
    rw [e, Nat.add_comm (c + 1)] at h2
    have h3 : c * (c + 1) ≤ (t + 5) * W := add_le_cancel _ _ _ h2
    have h4 : c * (c + 1) ≤ 2 * t * W := Nat.le_trans h3 (Nat.mul_le_mul_right W (t5 t ht))
    have sq := Nat.mul_le_mul h4 h4
    have e1 : 2 * t * W * (2 * t * W) = 4 * (t * t) * (W * W) := by lib_nat
    rw [e1] at sq
    have p : 4 * (t * t) * (W * W) ≤ 4 * (c + 1) * (W * W) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hlo)
    have e2 : c * (c + 1) * (c * (c + 1)) = (c + 1) * ((c + 1) * c * c) := by lib_nat
    have e3 : 4 * (c + 1) * (W * W) = (c + 1) * (4 * (W * W)) := by lib_nat
    rw [e2] at sq
    rw [e3] at p
    have q := mul_le_cancel c _ _ (Nat.le_trans sq p)
    exact Nat.le_trans q (Nat.mul_le_mul_right _ (by decide : 4 ≤ 36))

end LibAccWires32Sq

#print axioms LibAccWires32Sq.mul_le_cancel
#print axioms LibAccWires32Sq.sq4
#print axioms LibAccWires32Sq.t5
#print axioms LibAccWires32Sq.wires32_sq
