/-
  lib/acc/AccAffineBlocks.lean — T46 shared library, P vs NP cell 5' (round 805). **Affine functions split over
  blocks.** Let Theta be F_2-affine along a set Z of directions closed under addition and containing 0:
  Theta (x + (b + c)) = Theta (x + b) xor Theta (x + c) xor Theta x for b, c in Z. Then for blocks b_1, ..., b_q in Z,
  Theta (x + (b_1 + ... + b_q)) = xor of Theta (x + b_j) over j, xor Theta x when q is even (aff_blocks). Used for the
  cluster pair property: a value at a far point is an XOR of values at points that differ by one zero-sum block. Lean 4
  core only, proofs by hand, no axioms.
-/
import lib.acc.AccMixMod3Clu
namespace LibAccAffineBlocks
set_option autoImplicit false

variable {α : Type} (add : α → α → α) (zero : α)

def sumL : List α → α
  | [] => zero
  | b :: bs => add b (sumL bs)

def xorV (f : α → Bool) : List α → Bool
  | [] => false
  | b :: bs => xor (f b) (xorV f bs)

def par : List α → Bool
  | [] => true
  | _ :: bs => !(par bs)

theorem sum_Z (Z : α → Prop) (hz : Z zero) (hadd : ∀ b c, Z b → Z c → Z (add b c)) :
    ∀ bs : List α, (∀ b, b ∈ bs → Z b) → Z (sumL add zero bs)
  | [], _ => hz
  | b :: bs, h => hadd b _ (h b (List.Mem.head bs)) (sum_Z Z hz hadd bs (fun d hd => h d (List.Mem.tail b hd)))

theorem xor_assoc4 (a b c d : Bool) : xor (xor a (xor b c)) d = xor a (xor (xor b d) c) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

/-- **An affine function splits over zero-direction blocks.** -/
theorem aff_blocks (Z : α → Prop) (hz : Z zero) (hadd : ∀ b c, Z b → Z c → Z (add b c))
    (Θ : α → Bool) (hx0 : ∀ x, Θ (add x zero) = Θ x)
    (haff : ∀ x b c, Z b → Z c → Θ (add x (add b c)) = xor (xor (Θ (add x b)) (Θ (add x c))) (Θ x)) (x : α) :
    ∀ bs : List α, (∀ b, b ∈ bs → Z b) →
      Θ (add x (sumL add zero bs)) = xor (xorV (fun b => Θ (add x b)) bs) (cond (par bs) (Θ x) false)
  | [], _ => by
    show Θ (add x zero) = xor false (Θ x)
    rw [hx0]; cases Θ x <;> rfl
  | b :: bs, h => by
    have hb := h b (List.Mem.head bs)
    have hbs : ∀ d, d ∈ bs → Z d := fun d hd => h d (List.Mem.tail b hd)
    show Θ (add x (add b (sumL add zero bs))) =
      xor (xor (Θ (add x b)) (xorV (fun b => Θ (add x b)) bs)) (cond (!(par bs)) (Θ x) false)
    rw [haff x b _ hb (sum_Z add zero Z hz hadd bs hbs), aff_blocks Z hz hadd Θ hx0 haff x bs hbs]
    cases par bs <;> cases Θ (add x b) <;> cases xorV (fun b => Θ (add x b)) bs <;> cases Θ x <;> rfl

end LibAccAffineBlocks

#print axioms LibAccAffineBlocks.sumL
#print axioms LibAccAffineBlocks.xorV
#print axioms LibAccAffineBlocks.par
#print axioms LibAccAffineBlocks.sum_Z
#print axioms LibAccAffineBlocks.xor_assoc4
#print axioms LibAccAffineBlocks.aff_blocks
