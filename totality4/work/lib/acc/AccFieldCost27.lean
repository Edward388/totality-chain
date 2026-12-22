/-
  lib/acc/AccFieldCost27.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), M4 count F27: the variable
  translation tr n of AccModelTr (variables ≥ n read as n, MOD 0 as OR) and the wrapping wrapA, counted one step per
  node:
      (trC n f).1 = tr n f,   (trC n f).2 = szA f + lvA f                                    (trC_val, trC_cnt)
  so the formula gOf of the table (AccFieldCost26) costs 2^k·(szA f + (k + 2)·lvA f) + 1 (orRestC) plus
  szA + lvA of the restricted formula plus 1 for the wrapping.
    trC, trLC, trC_val, trLC_val, trC_cnt, trLC_cnt, wrapC, wrapC_val
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFieldCost26

namespace LibAccFieldCost27
open Found.Pnp815 LibAccModelTr LibAccCompose

mutual
/-- the counted translation. -/
def trC (n : Nat) : AF → AF × Nat
  | .var i => (match Nat.blt i n with
    | true => .var i
    | false => .var n, 1)
  | .neg f => (.neg (trC n f).1, (trC n f).2 + 1)
  | .andG l => (.andG (trLC n l).1, (trLC n l).2 + 1)
  | .orG l => (.orG (trLC n l).1, (trLC n l).2 + 1)
  | .modG m l => (match m with
    | 0 => .orG (trLC n l).1
    | m + 1 => .modG (m + 1) (trLC n l).1, (trLC n l).2 + 1)
def trLC (n : Nat) : AFL → AFL × Nat
  | .nil => (.nil, 0)
  | .cons f l => (.cons (trC n f).1 (trLC n l).1, (trC n f).2 + (trLC n l).2)
end

mutual
theorem trC_val (n : Nat) : ∀ f : AF, (trC n f).1 = tr n f
  | .var _ => rfl
  | .neg f => by show AF.neg (trC n f).1 = AF.neg (tr n f); rw [trC_val n f]
  | .andG l => by show AF.andG (trLC n l).1 = AF.andG (trL n l); rw [trLC_val n l]
  | .orG l => by show AF.orG (trLC n l).1 = AF.orG (trL n l); rw [trLC_val n l]
  | .modG 0 l => by show AF.orG (trLC n l).1 = AF.orG (trL n l); rw [trLC_val n l]
  | .modG (m + 1) l => by show AF.modG (m + 1) (trLC n l).1 = AF.modG (m + 1) (trL n l); rw [trLC_val n l]
theorem trLC_val (n : Nat) : ∀ l : AFL, (trLC n l).1 = trL n l
  | .nil => rfl
  | .cons f l => by
    show AFL.cons (trC n f).1 (trLC n l).1 = AFL.cons (tr n f) (trL n l)
    rw [trC_val n f, trLC_val n l]
end

mutual
theorem trC_cnt (n : Nat) : ∀ f : AF, (trC n f).2 = szA f + lvA f
  | .var _ => rfl
  | .neg f => by
    show (trC n f).2 + 1 = szA f + 1 + lvA f
    rw [trC_cnt n f]; generalize szA f = a; generalize lvA f = b; lib_nat
  | .andG l => by
    show (trLC n l).2 + 1 = szL l + 1 + lvL l
    rw [trLC_cnt n l]; generalize szL l = a; generalize lvL l = b; lib_nat
  | .orG l => by
    show (trLC n l).2 + 1 = szL l + 1 + lvL l
    rw [trLC_cnt n l]; generalize szL l = a; generalize lvL l = b; lib_nat
  | .modG 0 l => by
    show (trLC n l).2 + 1 = szL l + 1 + lvL l
    rw [trLC_cnt n l]; generalize szL l = a; generalize lvL l = b; lib_nat
  | .modG (_ + 1) l => by
    show (trLC n l).2 + 1 = szL l + 1 + lvL l
    rw [trLC_cnt n l]; generalize szL l = a; generalize lvL l = b; lib_nat
theorem trLC_cnt (n : Nat) : ∀ l : AFL, (trLC n l).2 = szL l + lvL l
  | .nil => rfl
  | .cons f l => by
    show (trC n f).2 + (trLC n l).2 = szA f + szL l + (lvA f + lvL l)
    rw [trC_cnt n f, trLC_cnt n l]
    generalize szA f = a; generalize szL l = b; generalize lvA f = c; generalize lvL l = d; lib_nat
end

/-- the counted wrapping: one node. -/
def wrapC (g : AF) : AF × Nat := (wrapA g, 1)

theorem wrapC_val (g : AF) : (wrapC g).1 = wrapA g := rfl

end LibAccFieldCost27

#print axioms LibAccFieldCost27.trC_val
#print axioms LibAccFieldCost27.trLC_val
#print axioms LibAccFieldCost27.trC_cnt
#print axioms LibAccFieldCost27.trLC_cnt
#print axioms LibAccFieldCost27.wrapC_val
