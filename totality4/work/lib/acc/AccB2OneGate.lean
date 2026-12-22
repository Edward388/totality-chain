/-
  lib/acc/AccB2OneGate.lean — T46 shared library, P vs NP cell 5' (round 497). One MOD_6 gate cannot compute b2 on
  6 inputs: for weights x_0..x_5 < 6 and any phi, phi of the weighted sum mod 6 is not the second bit of the input
  count on all 64 inputs (b2_one_gate). Proof: a list of 34 input pairs with different b2 such that every weight
  vector gives equal sums on one of them, checked by the kernel (allW_true, decide +kernel).
    bitM, val6, b2c, anyL, allN, InL, anyL_sound, allN_sound, band_l, band_r, allW_true, b2_one_gate
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.BoolNat
import lib.ModN
namespace LibAccB2OneGate
set_option autoImplicit false

/-- coordinate j of input index M (M < 64; coordinate 0 is the high bit). -/
def bitM (M j : Nat) : Bool := Nat.beq ((M / Nat.pow 2 (5 - j)) % 2) 1

def val6 (x0 x1 x2 x3 x4 x5 M : Nat) : Nat :=
  (cond (bitM M 0) x0 0 + cond (bitM M 1) x1 0 + cond (bitM M 2) x2 0 + cond (bitM M 3) x3 0
    + cond (bitM M 4) x4 0 + cond (bitM M 5) x5 0) % 6

def cntM (M : Nat) : Nat :=
  cond (bitM M 0) 1 0 + cond (bitM M 1) 1 0 + cond (bitM M 2) 1 0 + cond (bitM M 3) 1 0 + cond (bitM M 4) 1 0
    + cond (bitM M 5) 1 0

/-- second bit of the input count. -/
def b2c (M : Nat) : Bool := Nat.ble 2 (cntM M % 4)

def anyL (f : Nat × Nat → Bool) : List (Nat × Nat) → Bool
  | [] => false
  | p :: L => f p || anyL f L

def allN (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => allN p n && p n

inductive InL (p : Nat × Nat) : List (Nat × Nat) → Prop
  | head (L : List (Nat × Nat)) : InL p (p :: L)
  | tail (q : Nat × Nat) (L : List (Nat × Nat)) : InL p L → InL p (q :: L)

theorem anyL_sound (f : Nat × Nat → Bool) : ∀ L, anyL f L = true → ∃ p, InL p L ∧ f p = true
  | [], h => Bool.noConfusion h
  | p :: L, h => by
    cases e : f p
    · have h' : anyL f L = true := by
        have w : (f p || anyL f L) = true := h
        rw [e] at w; exact w
      obtain ⟨q, hq, fq⟩ := anyL_sound f L h'
      exact ⟨q, InL.tail p L hq, fq⟩
    · exact ⟨p, InL.head L, e⟩

theorem band_l {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a
  · exact Bool.noConfusion h
  · rfl

theorem band_r {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a
  · exact Bool.noConfusion h
  · exact h

theorem allN_sound (p : Nat → Bool) : ∀ n, allN p n = true → ∀ i, i < n → p i = true
  | 0, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | n + 1, h, i, hi => by
    have h1 : allN p n = true := band_l h
    have h2 : p n = true := band_r h
    match Nat.lt_or_ge i n with
    | .inl l => exact allN_sound p n h1 i l
    | .inr g =>
      have e : i = n := Nat.le_antisymm (Nat.le_of_lt_succ hi) g
      rw [e]; exact h2

def PL : List (Nat × Nat) := [(0, 3), (0, 5), (1, 6), (0, 6), (2, 3), (0, 7), (1, 3), (1, 5), (2, 5), (0, 9), (0, 11), (1, 9), (6, 8), (4, 9), (1, 14), (0, 13), (0, 14), (7, 8), (0, 17), (0, 19), (1, 17), (10, 16), (1, 22), (1, 24), (3, 4), (2, 13), (4, 11), (7, 16), (0, 33), (0, 35), (0, 63), (1, 33), (1, 63), (7, 32)]

def good (x0 x1 x2 x3 x4 x5 : Nat) (q : Nat × Nat) : Bool :=
  Nat.blt q.1 64 && Nat.blt q.2 64 && Nat.beq (val6 x0 x1 x2 x3 x4 x5 q.1) (val6 x0 x1 x2 x3 x4 x5 q.2)
    && !(b2c q.1 == b2c q.2)

def allW : Bool :=
  allN (fun x0 => allN (fun x1 => allN (fun x2 => allN (fun x3 => allN (fun x4 => allN (fun x5 =>
    anyL (good x0 x1 x2 x3 x4 x5) PL) 6) 6) 6) 6) 6) 6

theorem allW_true : allW = true := by decide +kernel

/-- **One MOD_6 gate does not compute b2 on 6 inputs.** -/
theorem b2_one_gate (x0 x1 x2 x3 x4 x5 : Nat) (h0 : x0 < 6) (h1 : x1 < 6) (h2 : x2 < 6) (h3 : x3 < 6) (h4 : x4 < 6)
    (h5 : x5 < 6) (φ : Nat → Bool) (hφ : ∀ M, M < 64 → φ (val6 x0 x1 x2 x3 x4 x5 M) = b2c M) : False := by
  have s := allN_sound _ 6 allW_true x0 h0
  have s := allN_sound _ 6 s x1 h1
  have s := allN_sound _ 6 s x2 h2
  have s := allN_sound _ 6 s x3 h3
  have s := allN_sound _ 6 s x4 h4
  have s := allN_sound _ 6 s x5 h5
  obtain ⟨q, _, hq⟩ := anyL_sound _ PL s
  have a1 := band_l hq
  have hne := band_r hq
  have a2 := band_l a1
  have heq := band_r a1
  have l1 := band_l a2
  have l2 := band_r a2
  have e1 := hφ q.1 (LibBoolNat.blt_lt l1)
  have e2 := hφ q.2 (LibBoolNat.blt_lt l2)
  have ev : val6 x0 x1 x2 x3 x4 x5 q.1 = val6 x0 x1 x2 x3 x4 x5 q.2 := LibMod.beq_true heq
  have hb : b2c q.1 = b2c q.2 := e1.symm.trans (ev ▸ e2)
  rw [hb] at hne
  have z : ∀ c : Bool, (!(c == c)) = false := fun c => by cases c <;> rfl
  rw [z] at hne
  exact Bool.noConfusion hne

end LibAccB2OneGate

#print axioms LibAccB2OneGate.anyL_sound
#print axioms LibAccB2OneGate.band_l
#print axioms LibAccB2OneGate.band_r
#print axioms LibAccB2OneGate.allN_sound
#print axioms LibAccB2OneGate.allW_true
#print axioms LibAccB2OneGate.b2_one_gate
