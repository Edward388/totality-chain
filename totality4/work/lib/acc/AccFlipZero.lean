/-
  lib/acc/AccFlipZero.lean — T46 shared library, P vs NP cell 5' (round 944a, joint kill rule of round 939, parity
  side). **Flipping kill positions.** At a position with w^(J i) = 1 the product functional weighs 0 and 1 alike, so
  flipping any set T of such positions leaves LfV unchanged (LfV_flip). Hence if a function is invariant under
  flipping a nonempty set T of kill positions, its LfV is 0 (flip_zero): the terms pair up and cancel in
  characteristic 2. This is the "dependent parity patterns" half of the round-939 rule. Lean 4 core only, proofs
  by hand, no axioms.
-/
import lib.acc.AccM3Joint
namespace LibAccFlipZero
set_option autoImplicit false
open LibAccF4
open LibAccM3Joint (LfV LfV_congr)
open LibAccSubXor (upd)

def flipT (T : Nat → Bool) (y : Nat → Bool) : Nat → Bool := fun i => xor (y i) (T i)

/-- T with position m cleared. -/
def clr (T : Nat → Bool) (m : Nat) : Nat → Bool := fun i => T i && !Nat.beq i m

theorem flip_upd (T : Nat → Bool) (y : Nat → Bool) (m : Nat) (b : Bool) :
    ∀ i, flipT T (upd y m b) i = upd (flipT (clr T m) y) m (xor b (T m)) i := fun i => by
  show xor (cond (Nat.beq i m) b (y i)) (T i) = cond (Nat.beq i m) (xor b (T m)) (xor (y i) (T i && !Nat.beq i m))
  cases h : Nat.beq i m
  · show xor (y i) (T i) = xor (y i) (T i && true)
    rw [Bool.and_true]
  · rw [Nat.eq_of_beq_eq_true h]; rfl

def Congr (φ : (Nat → Bool) → F4) : Prop := ∀ y y', (∀ i, y i = y' i) → φ y = φ y'

theorem congr_upd (φ : (Nat → Bool) → F4) (hφ : Congr φ) (m : Nat) (b : Bool) : Congr (fun y => φ (upd y m b)) :=
  fun y y' h => hφ _ _ (fun i => by
    show cond (Nat.beq i m) b (y i) = cond (Nat.beq i m) b (y' i)
    rw [h i])

theorem congr_flip (φ : (Nat → Bool) → F4) (hφ : Congr φ) (T : Nat → Bool) : Congr (fun y => φ (flipT T y)) :=
  fun y y' h => hφ _ _ (fun i => by
    show xor (y i) (T i) = xor (y' i) (T i)
    rw [h i])

theorem clr_sub (T : Nat → Bool) (m i : Nat) (h : clr T m i = true) : T i = true := by
  revert h; show (T i && !Nat.beq i m) = true → T i = true
  cases T i <;> intro h
  · exact Bool.noConfusion h
  · rfl

theorem clr_lt (T : Nat → Bool) (m : Nat) (hT : ∀ i, T i = true → i < m + 1) : ∀ i, clr T m i = true → i < m := by
  intro i h
  have h1 := hT i (clr_sub T m i h)
  have h2 : Nat.beq i m = false := by
    revert h; show (T i && !Nat.beq i m) = true → Nat.beq i m = false
    cases Nat.beq i m
    · intro _; rfl
    · intro h; revert h; cases T i <;> intro h <;> exact Bool.noConfusion h
  match Nat.lt_or_ge i m with
  | .inl hl => exact hl
  | .inr hg =>
    have e : i = m := Nat.le_antisymm (Nat.le_of_lt_succ h1) hg
    rw [e, LibMod.beq_self] at h2
    exact Bool.noConfusion h2

theorem xor_false' (b : Bool) : xor b false = b := by cases b <;> rfl
theorem xor_true' (b : Bool) : xor b true = !b := by cases b <;> rfl

/-- **Flipping kill positions leaves the functional unchanged.** -/
theorem LfV_flip (J : Nat → Nat) : ∀ (m : Nat) (T : Nat → Bool) (ψ : (Nat → Bool) → F4), Congr ψ →
    (∀ i, T i = true → i < m) → (∀ i, T i = true → pw (J i) = .o) →
    LfV J m (fun y => ψ (flipT T y)) = LfV J m ψ
  | 0, T, ψ, hψ, hT, _ => hψ _ _ (fun i => by
      show xor false (T i) = false
      cases h : T i
      · rfl
      · exact absurd (hT i h) (Nat.not_lt_zero i))
  | m + 1, T, ψ, hψ, hT, hK => by
    show add (mul (pw (J m)) (LfV J m (fun y => ψ (flipT T (upd y m false)))))
      (LfV J m (fun y => ψ (flipT T (upd y m true))))
      = add (mul (pw (J m)) (LfV J m (fun y => ψ (upd y m false)))) (LfV J m (fun y => ψ (upd y m true)))
    have hb : ∀ b, LfV J m (fun y => ψ (flipT T (upd y m b))) = LfV J m (fun y => ψ (upd y m (xor b (T m)))) := fun b => by
      rw [LfV_congr J m _ (fun y => (fun z => ψ (upd z m (xor b (T m)))) (flipT (clr T m) y))
        (fun y => hψ _ _ (flip_upd T y m b))]
      exact LfV_flip J m (clr T m) _ (congr_upd ψ hψ m _) (clr_lt T m hT) (fun i h => hK i (clr_sub T m i h))
    rw [hb false, hb true]
    cases hTm : T m
    · rw [xor_false', xor_false']
    · rw [xor_true', xor_true']
      show add (mul (pw (J m)) (LfV J m (fun y => ψ (upd y m true)))) (LfV J m (fun y => ψ (upd y m false))) = _
      rw [hK m hTm]
      generalize LfV J m (fun y => ψ (upd y m true)) = X
      generalize LfV J m (fun y => ψ (upd y m false)) = Y
      cases X <;> cases Y <;> rfl

/-- **A function invariant under flipping a nonempty set of kill positions is killed.** -/
theorem flip_zero (J : Nat → Nat) : ∀ (n : Nat) (T : Nat → Bool) (φ : (Nat → Bool) → F4), Congr φ →
    (∀ i, T i = true → i < n) → (∃ i, T i = true) → (∀ i, T i = true → pw (J i) = .o) →
    (∀ y, φ (flipT T y) = φ y) → LfV J n φ = .z
  | 0, T, _, _, hT, ⟨i, hi⟩, _, _ => absurd (hT i hi) (Nat.not_lt_zero i)
  | m + 1, T, φ, hφ, hT, hne, hK, hinv => by
    show add (mul (pw (J m)) (LfV J m (fun y => φ (upd y m false)))) (LfV J m (fun y => φ (upd y m true))) = .z
    cases hTm : T m
    · have lt : ∀ i, T i = true → i < m := fun i h => by
        match Nat.lt_or_ge i m with
        | .inl hl => exact hl
        | .inr hg =>
          have e : i = m := Nat.le_antisymm (Nat.le_of_lt_succ (hT i h)) hg
          rw [e, hTm] at h; exact Bool.noConfusion h
      have z : ∀ b, LfV J m (fun y => φ (upd y m b)) = .z := fun b =>
        flip_zero J m T _ (congr_upd φ hφ m b) lt hne hK (fun y => by
          show φ (upd (flipT T y) m b) = φ (upd y m b)
          rw [← hinv (upd y m b)]
          exact hφ _ _ (fun i => by
            show cond (Nat.beq i m) b (xor (y i) (T i)) = xor (cond (Nat.beq i m) b (y i)) (T i)
            cases h : Nat.beq i m
            · rfl
            · rw [Nat.eq_of_beq_eq_true h, hTm]; show b = xor b false; rw [xor_false']))
      rw [z false, z true]; cases pw (J m) <;> rfl
    · have e1 : LfV J m (fun y => φ (upd y m true)) = LfV J m (fun y => φ (upd y m false)) := by
        have q : ∀ y, φ (upd y m true) = (fun z => φ (upd z m false)) (flipT (clr T m) y) := fun y => by
          rw [← hinv (upd y m true)]
          refine hφ _ _ (fun i => ?_)
          rw [flip_upd T y m true i, hTm]; rfl
        rw [LfV_congr J m _ _ q]
        exact LfV_flip J m (clr T m) _ (congr_upd φ hφ m false) (clr_lt T m hT) (fun i h => hK i (clr_sub T m i h))
      rw [e1, hK m hTm]
      generalize LfV J m (fun y => φ (upd y m false)) = X
      cases X <;> rfl

end LibAccFlipZero

#print axioms LibAccFlipZero.flip_upd
#print axioms LibAccFlipZero.congr_upd
#print axioms LibAccFlipZero.congr_flip
#print axioms LibAccFlipZero.clr_sub
#print axioms LibAccFlipZero.clr_lt
#print axioms LibAccFlipZero.xor_false'
#print axioms LibAccFlipZero.xor_true'
#print axioms LibAccFlipZero.LfV_flip
#print axioms LibAccFlipZero.flip_zero
