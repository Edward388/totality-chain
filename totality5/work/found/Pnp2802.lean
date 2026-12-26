/-
  T330 piece 2802. found/Pnp2802 -- W53s attack (d), step d-2: one half rejects many unit-zero inputs.
  Let e_i be the input that is 0 at i and 1 elsewhere. For i < n AND rejects e_i, so by top6_split (Pnp2800) at least
  one of the two halves (the mod 2 top, the mod 3 top) rejects e_i. Counting over i < n, the number of rejections by
  the mod 2 half plus the number by the mod 3 half is at least n (half_count), so one half rejects at least n/2 of the
  unit-zero inputs while accepting the all-ones input (half_many). Attack (d) then works with that single half.
    * eI, cntB, cnt_or, andB_eI, half_count, half_many.
  CIC dependence: none.
-/
import found.Pnp2801
namespace Found.Pnp2802
set_option autoImplicit false
open LibMod (md)
open Found.Pnp2579 (Gate)
open Found.Pnp2589 (cnt)

def eI (i : Nat) : Nat -> Bool := fun k => !(Nat.beq k i)

def cntB (p : Nat -> Bool) : Nat -> Nat
  | 0 => 0
  | n + 1 => cntB p n + cond (p n) 1 0

theorem cnt_or (p r : Nat -> Bool) : forall n, (forall i, i < n -> (p i || r i) = true) -> n ≤ cntB p n + cntB r n
  | 0, _ => Nat.zero_le _
  | n + 1, h => by
    show n + 1 ≤ (cntB p n + cond (p n) 1 0) + (cntB r n + cond (r n) 1 0)
    have ih := cnt_or p r n (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have hn := h n (Nat.lt_succ_self n)
    generalize cntB p n = A at ih
    generalize cntB r n = B at ih
    cases hp : p n with
    | true =>
      show n + 1 ≤ A + 1 + (B + cond (r n) 1 0)
      have : A + 1 + B ≤ A + 1 + (B + cond (r n) 1 0) := Nat.add_le_add_left (Nat.le_add_right _ _) _
      refine Nat.le_trans ?_ this
      rw [Nat.add_right_comm]
      exact Nat.succ_le_succ ih
    | false =>
      rw [hp] at hn
      have hr : r n = true := hn
      rw [hr]
      show n + 1 ≤ A + 0 + (B + 1)
      rw [Nat.add_zero, <- Nat.add_assoc]
      exact Nat.succ_le_succ ih

theorem andB_eI (n i : Nat) (hi : i < n) : LibAccDagAnd.andB (eI i) n = false :=
  Found.Pnp2683.andB_zero _ n i hi (by show (!(Nat.beq i i)) = false; rw [Found.Pnp2776.bself]; rfl)

/-- **The two halves together reject every unit-zero input.** -/
theorem half_count (n c : Nat) (gs : List Gate) (h : Found.Pnp2612.Top6 n c gs) :
    n ≤ cntB (fun i => !(Nat.beq (md 2 (c + cnt n (eI i) gs)) 0)) n + cntB (fun i => !(Nat.beq (md 3 (c + cnt n (eI i) gs)) 0)) n := by
  apply cnt_or
  intro i hi
  have e := Found.Pnp2800.top6_split n c gs h (eI i)
  rw [andB_eI n i hi] at e
  generalize Nat.beq (md 2 (c + cnt n (eI i) gs)) 0 = a at e
  generalize Nat.beq (md 3 (c + cnt n (eI i) gs)) 0 = b at e
  cases a <;> cases b
  · rfl
  · rfl
  · rfl
  · exact Bool.noConfusion e

/-- **One half rejects at least half of the unit-zero inputs.** -/
theorem half_many (n c : Nat) (gs : List Gate) (h : Found.Pnp2612.Top6 n c gs) :
    n ≤ 2 * cntB (fun i => !(Nat.beq (md 2 (c + cnt n (eI i) gs)) 0)) n \/
    n ≤ 2 * cntB (fun i => !(Nat.beq (md 3 (c + cnt n (eI i) gs)) 0)) n := by
  have hc := half_count n c gs h
  generalize cntB (fun i => !(Nat.beq (md 2 (c + cnt n (eI i) gs)) 0)) n = A at hc ⊢
  generalize cntB (fun i => !(Nat.beq (md 3 (c + cnt n (eI i) gs)) 0)) n = B at hc ⊢
  cases Nat.le_total B A with
  | inl hBA =>
    left
    refine Nat.le_trans hc ?_
    show A + B ≤ 2 * A
    rw [Nat.two_mul]
    exact Nat.add_le_add_left hBA A
  | inr hAB =>
    right
    refine Nat.le_trans hc ?_
    show A + B ≤ 2 * B
    rw [Nat.two_mul]
    exact Nat.add_le_add_right hAB B

end Found.Pnp2802

#print axioms Found.Pnp2802.cnt_or
#print axioms Found.Pnp2802.andB_eI
#print axioms Found.Pnp2802.half_count
#print axioms Found.Pnp2802.half_many
