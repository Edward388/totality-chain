/-
  lib/acc/AccSymSlice.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), 5' round 97: the slice facts behind
  round 96 (wall W26). On a window with no switch the output function is constant (sw_zero_const), so a SYM∘AND is
  constant on every rectangle whose sums stay in such a window; a window of length l has at most l switches
  (sw_le_len). The missing piece is the existence of large rectangles with a narrow sum window (log-rank type).
    ind_le, sw_le_len, ind_zero, az, sw_zero_const
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSymSwitch

namespace LibAccSymSlice
open LibAccSymSwitch

theorem ind_le : ∀ b : Bool, ind b ≤ 1
  | true => Nat.le_refl 1
  | false => Nat.zero_le 1

theorem sw_le_len (h : Nat → Bool) (a : Nat) : ∀ l, sw h a l ≤ l
  | 0 => Nat.le_refl 0
  | l + 1 => Nat.add_le_add (sw_le_len h a l) (ind_le _)

theorem ind_zero : ∀ x y : Bool, ind (xor x y) = 0 → y = x
  | false, false, _ => rfl
  | true, true, _ => rfl
  | false, true, h => Nat.noConfusion h
  | true, false, h => Nat.noConfusion h

theorem az : ∀ a b : Nat, a + b = 0 → a = 0 ∧ b = 0
  | _, 0, h => ⟨h, rfl⟩
  | _, _ + 1, h => Nat.noConfusion h

/-- **No switch in the window: the output function is constant there.** -/
theorem sw_zero_const (h : Nat → Bool) (a : Nat) : ∀ l, sw h a l = 0 → ∀ i, i ≤ l → h (a + i) = h a
  | 0, _, i, hi => by
    match Nat.le.dest hi with
    | ⟨0, hc⟩ =>
      have e : i = 0 := hc
      rw [e]; rfl
    | ⟨_ + 1, hc⟩ => exact Nat.noConfusion hc
  | l + 1, hs, i, hi => by
    have h1 : sw h a l = 0 := (az _ _ hs).1
    have h2 : ind (xor (h (a + l)) (h (a + l + 1))) = 0 := (az _ _ hs).2
    match Nat.le.dest hi with
    | ⟨0, hc⟩ =>
      have e : i = l + 1 := hc
      rw [e]
      exact (ind_zero _ _ h2).trans (sw_zero_const h a l h1 l (Nat.le_refl l))
    | ⟨c + 1, hc⟩ =>
      exact sw_zero_const h a l h1 i (Nat.le.intro (Nat.succ.inj (show i + c + 1 = l + 1 from hc)))

end LibAccSymSlice

#print axioms LibAccSymSlice.ind_le
#print axioms LibAccSymSlice.sw_le_len
#print axioms LibAccSymSlice.ind_zero
#print axioms LibAccSymSlice.az
#print axioms LibAccSymSlice.sw_zero_const
