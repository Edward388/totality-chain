/-
  bsd/Sel2Mod8.lean — T39 goal G906a4-3d2f-5c1: the 2-adic input of the 2-descent for n = 2.
  All four non-torsion sign patterns of the descent on y² = x³ − 4x reduce to the same system
      X² = Y² + 2Z²,   W² + Y² = 2Z²,   Y odd,
  which has no solution in natural numbers: modulo 8 the second equation forces W and then Z odd,
  and then X² ≡ 1 + 2 = 3, which is not a square modulo 8. The residues are checked by one rfl over
  the 8⁴ residue tuples (allB, a Bool table with its soundness lemma).
    allB, allB_sound, beq_of_eq, add_c, mul_c, sq_c, bad, chk, chk_true, no_sol8
  Lean 4 core plus lib/SqRes24 (md_div), bsd/BoxN (and_l, and_r).
-/
import lib.SqRes24
import bsd.BoxN

namespace Sel2Mod8
open LibMod LibSqRes24 BoxN

/-- p 0, …, p (n − 1) all true -/
def allB : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | k + 1, p => p k && allB k p

theorem allB_sound : ∀ (n : Nat) (p : Nat → Bool), allB n p = true → ∀ r, r < n → p r = true
  | 0, _, _, r, hr => absurd hr (Nat.not_lt_zero r)
  | k + 1, p, h, r, hr => by
    cases Nat.lt_or_ge r k with
    | inl h3 => exact allB_sound k p (and_r h) r h3
    | inr h3 => exact (Nat.le_antisymm (Nat.le_of_lt_succ hr) h3) ▸ and_l h

theorem beq_of_eq {a b : Nat} (h : a = b) : Nat.beq a b = true := h ▸ beq_self a

theorem pos8 : 0 < 8 := Nat.succ_pos 7

theorem add_c {a a' b b' : Nat} (h1 : md 8 a = md 8 a') (h2 : md 8 b = md 8 b') :
    md 8 (a + b) = md 8 (a' + b') := by
  rw [md_add pos8 a b, md_add pos8 a' b', h1, h2]

theorem mul_c {a a' b b' : Nat} (h1 : md 8 a = md 8 a') (h2 : md 8 b = md 8 b') :
    md 8 (a * b) = md 8 (a' * b') := by
  rw [md_mul pos8 a b, md_mul pos8 a' b', h1, h2]

theorem sq_c (a : Nat) : md 8 (md 8 a * md 8 a) = md 8 (a * a) :=
  mul_c (md_md pos8 a) (md_md pos8 a)

/-- the residue tuple (x, y, z, w) satisfies the system modulo 8 -/
def bad (x y z w : Nat) : Bool :=
  Nat.beq (md 8 (x * x)) (md 8 (y * y + 2 * (z * z))) && Nat.beq (md 8 (w * w + y * y)) (md 8 (2 * (z * z))) &&
    Nat.beq (md 2 y) 1

def chk : Bool :=
  allB 8 (fun x => allB 8 (fun y => allB 8 (fun z => allB 8 (fun w => !(bad x y z w)))))

set_option maxRecDepth 400000 in
theorem chk_true : chk = true := rfl

/-- **X² = Y² + 2Z², W² + Y² = 2Z² has no solution with Y odd.** -/
theorem no_sol8 (X Y Z W : Nat) (h1 : X * X = Y * Y + 2 * (Z * Z)) (h2 : W * W + Y * Y = 2 * (Z * Z))
    (hY : md 2 Y = 1) : False := by
  have e1 : md 8 (md 8 X * md 8 X) = md 8 (md 8 Y * md 8 Y + 2 * (md 8 Z * md 8 Z)) := by
    rw [sq_c X, add_c (sq_c Y) (mul_c rfl (sq_c Z)), h1]
  have e2 : md 8 (md 8 W * md 8 W + md 8 Y * md 8 Y) = md 8 (2 * (md 8 Z * md 8 Z)) := by
    rw [add_c (sq_c W) (sq_c Y), mul_c rfl (sq_c Z), h2]
  have e3 : md 2 (md 8 Y) = 1 := (md_div (Nat.succ_pos 1) ⟨4, rfl⟩ Y).trans hY
  have hb : bad (md 8 X) (md 8 Y) (md 8 Z) (md 8 W) = true := by
    show (Nat.beq _ _ && Nat.beq _ _ && Nat.beq _ _) = true
    rw [beq_of_eq e1, beq_of_eq e2, beq_of_eq e3]
    rfl
  have hc := allB_sound 8 _ (allB_sound 8 _ (allB_sound 8 _ (allB_sound 8 _ chk_true _ (md_lt pos8 X)) _
    (md_lt pos8 Y)) _ (md_lt pos8 Z)) _ (md_lt pos8 W)
  rw [hb] at hc
  exact Bool.noConfusion hc

end Sel2Mod8

#print axioms Sel2Mod8.allB_sound
#print axioms Sel2Mod8.beq_of_eq
#print axioms Sel2Mod8.add_c
#print axioms Sel2Mod8.mul_c
#print axioms Sel2Mod8.sq_c
#print axioms Sel2Mod8.chk_true
#print axioms Sel2Mod8.no_sol8
