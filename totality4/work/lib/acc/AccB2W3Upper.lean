/-
  lib/acc/AccB2W3Upper.lean — T46 shared library, P vs NP cell 5' (round 842). **An explicit XOR-of-MOD_6 circuit for
  the second count bit using weight 3.** Gate i gives input i weight 1 and every input j < i weight 3 (aW3), and
  outputs [sum mod 6 = 4], i.e. x_i AND parity(x_0 .. x_{i-1}); the XOR of gates 0 .. n-1 is the second count bit
  b2f (cntB x n) (b2_w3). With i + 1 wires in gate i this is n (n + 1) / 2 wires: weight 3 does not make the second
  count bit cheap (round 840). Helpers: sw_lo / sw_hi (the weighted sum is 3 * count below i plus x_i), md6_3c, b2f_step.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccXorAsMod6
namespace LibAccB2W3Upper
set_option autoImplicit false
open LibMod (md)
open LibAccMod2Affine (sw)
open LibAccSubXor (cntB)
open LibAccSubXorTop (xsF b2f)

def aW3 (i j : Nat) : Nat := cond (Nat.beq j i) 1 (cond (Nat.blt j i) 3 0)

def par2 : Nat → Bool
  | 0 => false
  | 1 => true
  | c + 2 => par2 c

theorem beq_lt (j i : Nat) (h : j < i) : Nat.beq j i = false := by
  cases hb : Nat.beq j i
  · rfl
  · rw [LibMod.beq_true hb] at h; exact absurd h (Nat.lt_irrefl i)

theorem sw_lo (i : Nat) (x : Nat → Bool) : ∀ k, k ≤ i → sw (aW3 i) x k = 3 * cntB x k
  | 0, _ => rfl
  | k + 1, h => by
    show sw (aW3 i) x k + cond (x k) (aW3 i k) 0 = 3 * (cntB x k + cond (x k) 1 0)
    have hk : k < i := h
    have ea : aW3 i k = 3 := by
      show cond (Nat.beq k i) 1 (cond (Nat.blt k i) 3 0) = 3
      rw [beq_lt k i hk, show Nat.blt k i = true from Nat.ble_eq_true_of_le hk]; rfl
    rw [sw_lo i x k (Nat.le_of_lt hk), ea, Nat.mul_add]
    cases x k <;> rfl

theorem sw_hi (i : Nat) (x : Nat → Bool) : ∀ d, sw (aW3 i) x (i + 1 + d) = 3 * cntB x i + cond (x i) 1 0
  | 0 => by
    show sw (aW3 i) x i + cond (x i) (aW3 i i) 0 = _
    have ea : aW3 i i = 1 := by show cond (Nat.beq i i) 1 _ = 1; rw [LibMod.beq_self]; rfl
    rw [sw_lo i x i (Nat.le_refl i), ea]
  | d + 1 => by
    show sw (aW3 i) x (i + 1 + d) + cond (x (i + 1 + d)) (aW3 i (i + 1 + d)) 0 = _
    have ea : aW3 i (i + 1 + d) = 0 := by
      have hne : Nat.beq (i + 1 + d) i = false := by
        cases hb : Nat.beq (i + 1 + d) i
        · rfl
        · have e := LibMod.beq_true hb
          have : i + 1 ≤ i := by
            have := Nat.le_add_right (i + 1) d; rw [e] at this; exact this
          exact absurd this (Nat.not_succ_le_self i)
      have hnl : Nat.blt (i + 1 + d) i = false := by
        cases hb : Nat.blt (i + 1 + d) i
        · rfl
        · have h1 := Nat.le_of_ble_eq_true hb
          have h2 : i + 1 ≤ i := Nat.le_trans (Nat.le_trans (Nat.le_add_right (i + 1) d) (Nat.le_succ _)) h1
          exact absurd h2 (Nat.not_succ_le_self i)
      show cond (Nat.beq (i + 1 + d) i) 1 (cond (Nat.blt (i + 1 + d) i) 3 0) = 0
      rw [hne, hnl]; rfl
    rw [sw_hi i x d, ea]
    cases x (i + 1 + d) <;> rfl

theorem md6_add6 (X : Nat) : md 6 (X + 6) = md 6 X := by
  rw [← LibMod.md_add_r (by decide)]; rfl

theorem md6_3c (b : Bool) : ∀ c, Nat.beq (md 6 (3 * c + cond b 1 0)) 4 = (b && par2 c)
  | 0 => by cases b <;> rfl
  | 1 => by cases b <;> rfl
  | c + 2 => by
    have e : 3 * (c + 2) + cond b 1 0 = (3 * c + cond b 1 0) + 6 := by
      generalize cond b 1 0 = t; generalize c = u; lib_nat
    rw [e, md6_add6, md6_3c b c]; rfl

theorem b2f_step (b : Bool) : ∀ c, b2f (c + cond b 1 0) = xor (b2f c) (b && par2 c)
  | 0 => by cases b <;> rfl
  | 1 => by cases b <;> rfl
  | 2 => by cases b <;> rfl
  | 3 => by cases b <;> rfl
  | c + 4 => by
    have e : c + 4 + cond b 1 0 = (c + cond b 1 0) + 4 := by
      generalize cond b 1 0 = t; lib_nat
    rw [e]
    show b2f (c + cond b 1 0) = xor (b2f c) (b && par2 (c + 2))
    rw [b2f_step b c]; rfl

/-- **The XOR of the weight-3 gates is the second count bit.** -/
theorem b2_w3 (N : Nat) (x : Nat → Bool) : ∀ n, n ≤ N →
    xsF (fun i y => Nat.beq (md 6 (sw (aW3 i) y N)) 4) n x = b2f (cntB x n)
  | 0, _ => rfl
  | n + 1, h => by
    show xor (xsF (fun i y => Nat.beq (md 6 (sw (aW3 i) y N)) 4) n x) (Nat.beq (md 6 (sw (aW3 n) x N)) 4)
      = b2f (cntB x n + cond (x n) 1 0)
    obtain ⟨d, hd⟩ := Nat.le.dest h
    rw [b2_w3 N x n (Nat.le_of_succ_le h), ← hd, sw_hi n x d, md6_3c, b2f_step]

end LibAccB2W3Upper

#print axioms LibAccB2W3Upper.aW3
#print axioms LibAccB2W3Upper.par2
#print axioms LibAccB2W3Upper.beq_lt
#print axioms LibAccB2W3Upper.sw_lo
#print axioms LibAccB2W3Upper.sw_hi
#print axioms LibAccB2W3Upper.md6_add6
#print axioms LibAccB2W3Upper.md6_3c
#print axioms LibAccB2W3Upper.b2f_step
#print axioms LibAccB2W3Upper.b2_w3
