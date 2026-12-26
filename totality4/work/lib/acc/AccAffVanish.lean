/-
  lib/acc/AccAffVanish.lean — T46 shared library, P vs NP cell 5' (round 810). **Vanishing on the far points forces
  vanishing at the base.** Let Theta be F_2-affine along a set Z of directions closed under addition (as in
  AccAffineBlocks), with an associative addition. For blocks b_1, ..., b_q in Z: if Theta vanishes at x + (sum of all
  blocks) and at x + (sum of all blocks but one) for every choice of the dropped block, then Theta x = false (vanish).
  For the cluster pair property: x is the pair, x + blocks are large sets missing only the remainder (and one block).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMixCluAff
namespace LibAccAffVanish
set_option autoImplicit false
open LibAccAffineBlocks (sumL sum_Z)

variable {α : Type} (add : α → α → α) (zero : α)

def drop1 : List α → Nat → List α
  | [], _ => []
  | _ :: bs, 0 => bs
  | b :: bs, j + 1 => b :: drop1 bs j

theorem xor_ff (q : Bool) (h : false = xor (xor false false) q) : q = false := by
  revert h; cases q <;> intro h <;> first | rfl | exact absurd h (by decide)

/-- **An affine function vanishing at the full sum and at every sum with one block dropped vanishes at the base.** -/
theorem vanish (Z : α → Prop) (hz : Z zero) (hadd : ∀ b c, Z b → Z c → Z (add b c))
    (Θ : α → Bool) (hx0 : ∀ x, Θ (add x zero) = Θ x)
    (haff : ∀ x b c, Z b → Z c → Θ (add x (add b c)) = xor (xor (Θ (add x b)) (Θ (add x c))) (Θ x))
    (hassoc : ∀ x y z, add x (add y z) = add (add x y) z) :
    ∀ bs : List α, (∀ b, b ∈ bs → Z b) → ∀ x, Θ (add x (sumL add zero bs)) = false →
      (∀ j, Θ (add x (sumL add zero (drop1 bs j))) = false) → Θ x = false
  | [], _, x, h0, _ => by
    have e : Θ (add x zero) = false := h0
    rw [hx0] at e; exact e
  | b :: rest, hb, x, h0, h1 => by
    have hb0 := hb b (List.Mem.head rest)
    have hr : ∀ d, d ∈ rest → Z d := fun d hd => hb d (List.Mem.tail b hd)
    have h0' : Θ (add x (add b (sumL add zero rest))) = false := h0
    have hxb : Θ (add x b) = false := by
      refine vanish Z hz hadd Θ hx0 haff hassoc rest hr (add x b) ?_ ?_
      · rw [← hassoc]; exact h0'
      · intro j
        have e : Θ (add x (add b (sumL add zero (drop1 rest j)))) = false := h1 (j + 1)
        rw [← hassoc]; exact e
    have hrr : Θ (add x (sumL add zero rest)) = false := h1 0
    have a := haff x b (sumL add zero rest) hb0 (sum_Z add zero Z hz hadd rest hr)
    rw [h0', hxb, hrr] at a
    exact xor_ff (Θ x) a

end LibAccAffVanish

#print axioms LibAccAffVanish.drop1
#print axioms LibAccAffVanish.xor_ff
#print axioms LibAccAffVanish.vanish
