/-
  lib/acc/AccMixBridge.lean — T46 shared library, P vs NP cell 5' (round 778). **From functions to the masks of
  AccMixWin.** msk f is the 6-bit mask of f on 0..5. bit (msk f) o = f o for o < 6 (bit_msk); for f of period 6,
  st (msk f) = msk (D1 f) (st_msk) and so Dk (msk f) k = msk (D1^k f) (Dk_msk); msk f < 64 (msk_lt); if f has the W
  property and some value true then Wprop (msk f) holds, so msk f is in the table Wtab (msk_W).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMixW
namespace LibAccMixBridge
set_option autoImplicit false
open LibAccMixDiff (Dw Dpow Dw_congr Per6 Dw_per Dpow_per)
open LibAccMixWin (bit sumB st Dk Wprop Wtab memL allB W_ok)
open LibAccMixW (Wp)

def msk (f : Nat → Bool) : Nat := sumB 6 fun i => cond (f i) (2 ^ i) 0

theorem msk_congr (f g : Nat → Bool) (h : ∀ i, i < 6 → f i = g i) : msk f = msk g := by
  show sumB 6 (fun i => cond (f i) (2 ^ i) 0) = sumB 6 (fun i => cond (g i) (2 ^ i) 0)
  have e : ∀ n, n ≤ 6 → sumB n (fun i => cond (f i) (2 ^ i) 0) = sumB n (fun i => cond (g i) (2 ^ i) 0) := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hn
      show sumB n _ + cond (f n) (2 ^ n) 0 = sumB n _ + cond (g n) (2 ^ n) 0
      rw [ih (Nat.le_of_succ_le hn), h n hn]
  exact e 6 (Nat.le_refl 6)

theorem msk_eq (f : Nat → Bool) : msk f = msk (fun i => cond (Nat.beq i 0) (f 0) (cond (Nat.beq i 1) (f 1)
    (cond (Nat.beq i 2) (f 2) (cond (Nat.beq i 3) (f 3) (cond (Nat.beq i 4) (f 4) (f 5)))))) :=
  msk_congr _ _ (fun i hi => by
    match i, hi with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | 3, _ => rfl
    | 4, _ => rfl
    | 5, _ => rfl
    | k + 6, h => exact absurd h (Nat.not_lt_of_ge (Nat.le_add_left 6 k)))

theorem bit_msk (f : Nat → Bool) (o : Nat) (ho : o < 6) : bit (msk f) o = f o := by
  rw [msk_eq f]
  match o, ho with
  | 0, _ => cases f 0 <;> cases f 1 <;> cases f 2 <;> cases f 3 <;> cases f 4 <;> cases f 5 <;> rfl
  | 1, _ => cases f 0 <;> cases f 1 <;> cases f 2 <;> cases f 3 <;> cases f 4 <;> cases f 5 <;> rfl
  | 2, _ => cases f 0 <;> cases f 1 <;> cases f 2 <;> cases f 3 <;> cases f 4 <;> cases f 5 <;> rfl
  | 3, _ => cases f 0 <;> cases f 1 <;> cases f 2 <;> cases f 3 <;> cases f 4 <;> cases f 5 <;> rfl
  | 4, _ => cases f 0 <;> cases f 1 <;> cases f 2 <;> cases f 3 <;> cases f 4 <;> cases f 5 <;> rfl
  | 5, _ => cases f 0 <;> cases f 1 <;> cases f 2 <;> cases f 3 <;> cases f 4 <;> cases f 5 <;> rfl
  | k + 6, h => exact absurd h (Nat.not_lt_of_ge (Nat.le_add_left 6 k))

theorem msk_lt (f : Nat → Bool) : msk f < 64 := by
  rw [msk_eq f]
  cases f 0 <;> cases f 1 <;> cases f 2 <;> cases f 3 <;> cases f 4 <;> cases f 5 <;> decide

theorem st_msk (f : Nat → Bool) (hf : Per6 f) : st (msk f) = msk (Dw 1 f) := by
  have e6 : f 6 = f 0 := hf 0
  rw [msk_congr (Dw 1 f) (fun i => cond (Nat.beq i 0) (xor (f 0) (f 1)) (cond (Nat.beq i 1) (xor (f 1) (f 2))
    (cond (Nat.beq i 2) (xor (f 2) (f 3)) (cond (Nat.beq i 3) (xor (f 3) (f 4)) (cond (Nat.beq i 4) (xor (f 4) (f 5))
      (xor (f 5) (f 0))))))) (fun i hi => by
    match i, hi with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | 3, _ => rfl
    | 4, _ => rfl
    | 5, _ => show xor (f 5) (f 6) = xor (f 5) (f 0); rw [e6]
    | k + 6, h => exact absurd h (Nat.not_lt_of_ge (Nat.le_add_left 6 k))), msk_eq f]
  cases f 0 <;> cases f 1 <;> cases f 2 <;> cases f 3 <;> cases f 4 <;> cases f 5 <;> rfl

theorem Dk_msk (f : Nat → Bool) (hf : Per6 f) : ∀ k, Dk (msk f) k = msk (Dpow 1 k f)
  | 0 => rfl
  | k + 1 => by
    show st (Dk (msk f) k) = msk (Dw 1 (Dpow 1 k f))
    rw [Dk_msk f hf k]
    exact st_msk _ (Dpow_per 1 k f hf)

theorem allB_get (p : Nat → Bool) : ∀ n, allB n p = true → ∀ i, i < n → p i = true
  | 0, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | n + 1, h, i, hi => by
    have h' : (allB n p && p n) = true := h
    cases a : allB n p
    · rw [a] at h'; exact Bool.noConfusion h'
    · rw [a] at h'
      cases Nat.lt_or_ge i n with
      | inl l => exact allB_get p n a i l
      | inr g =>
        have e : i = n := Nat.le_antisymm (Nat.le_of_lt_succ hi) g
        rw [e]; exact h'

theorem Wprop_msk (f : Nat → Bool) (hw : Wp f) (hf : Per6 f) (hne : ∃ i, i < 6 ∧ f i = true) : Wprop (msk f) = true := by
  obtain ⟨i, hi, hti⟩ := hne
  have w0 := hw 0
  have w1 := hw 1
  have e6 : f 6 = f 0 := hf 0
  have e7 : f 7 = f 1 := hf 1
  have w2 := hw 2
  have w3 := hw 3
  rw [e6] at w2
  rw [e7] at w3
  have g0 : f 0 = xor (f 2) (f 4) := by revert w0; cases f 0 <;> cases f 2 <;> cases f 4 <;> intro w <;> first | rfl | exact absurd w (by decide)
  have g1 : f 1 = xor (f 3) (f 5) := by revert w1; cases f 1 <;> cases f 3 <;> cases f 5 <;> intro w <;> first | rfl | exact absurd w (by decide)
  rw [msk_eq f]
  have hti' : f i = true := hti
  match i, hi with
  | 0, _ => revert hti'; rw [g0, g1]; cases f 2 <;> cases f 3 <;> cases f 4 <;> cases f 5 <;> intro h <;> first | rfl | exact absurd h (by decide)
  | 1, _ => revert hti'; rw [g0, g1]; cases f 2 <;> cases f 3 <;> cases f 4 <;> cases f 5 <;> intro h <;> first | rfl | exact absurd h (by decide)
  | 2, _ => revert hti'; rw [g0, g1]; cases f 2 <;> cases f 3 <;> cases f 4 <;> cases f 5 <;> intro h <;> first | rfl | exact absurd h (by decide)
  | 3, _ => revert hti'; rw [g0, g1]; cases f 2 <;> cases f 3 <;> cases f 4 <;> cases f 5 <;> intro h <;> first | rfl | exact absurd h (by decide)
  | 4, _ => revert hti'; rw [g0, g1]; cases f 2 <;> cases f 3 <;> cases f 4 <;> cases f 5 <;> intro h <;> first | rfl | exact absurd h (by decide)
  | 5, _ => revert hti'; rw [g0, g1]; cases f 2 <;> cases f 3 <;> cases f 4 <;> cases f 5 <;> intro h <;> first | rfl | exact absurd h (by decide)
  | k + 6, h => exact absurd h (Nat.not_lt_of_ge (Nat.le_add_left 6 k))

/-- **A nonzero W-function's mask is in the table.** -/
theorem msk_W (f : Nat → Bool) (hw : Wp f) (hf : Per6 f) (hne : ∃ i, i < 6 ∧ f i = true) : memL Wtab (msk f) = true := by
  have a := allB_get _ 64 W_ok (msk f) (msk_lt f)
  rw [Wprop_msk f hw hf hne] at a
  exact a

end LibAccMixBridge

#print axioms LibAccMixBridge.msk
#print axioms LibAccMixBridge.msk_congr
#print axioms LibAccMixBridge.msk_eq
#print axioms LibAccMixBridge.bit_msk
#print axioms LibAccMixBridge.msk_lt
#print axioms LibAccMixBridge.st_msk
#print axioms LibAccMixBridge.Dk_msk
#print axioms LibAccMixBridge.allB_get
#print axioms LibAccMixBridge.Wprop_msk
#print axioms LibAccMixBridge.msk_W
