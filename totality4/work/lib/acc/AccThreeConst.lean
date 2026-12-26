/-
  lib/acc/AccThreeConst.lean — T46 shared library, P vs NP cell 5' (round 1101, block form K = 2 of PNP_MAG 1100).
  Three MOD_3 gates on S1, S2 and S1 + S2 (disjoint union, so the third count is the sum of the first two) whose XOR is
  constant on all residue pairs are all constant (three_const, by cases over the 2^10 gate tables). So in a block-form
  XOR circuit the blocking pattern u3 = u1 + u2 of PNP_MAG 1094 never comes from a cancelling relation.
    three_const
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSubXor
namespace LibAccThreeConst
set_option autoImplicit false
open LibAccDelta3 (T3 nc)
open LibAccSubXor (ev)

/-- **Three gates S1, S2, S1 + S2 with constant XOR are constant** (the forms a, b, a+b of two blocks): if
    f(a) xor g(b) xor h(a+b) = k for all residues a, b, then f, g, h are constant gate functions. -/
theorem three_const (f g h : T3) (k : Bool)
    (H : ∀ a b : Nat, xor (xor (ev f a) (ev g b)) (ev h (a + b)) = k) :
    nc f = false ∧ nc g = false ∧ nc h = false := by
  cases f with | mk f0 f1 f2 =>
  cases g with | mk g0 g1 g2 =>
  cases h with | mk h0 h1 h2 =>
  cases f0 <;> cases f1 <;> cases f2 <;> cases g0 <;> cases g1 <;> cases g2 <;> cases h0 <;> cases h1 <;> cases h2 <;>
    cases k <;> first
    | exact ⟨rfl, rfl, rfl⟩
    | exact absurd (H 0 0) (fun e => Bool.noConfusion e)
    | exact absurd (H 0 1) (fun e => Bool.noConfusion e)
    | exact absurd (H 0 2) (fun e => Bool.noConfusion e)
    | exact absurd (H 1 0) (fun e => Bool.noConfusion e)
    | exact absurd (H 1 1) (fun e => Bool.noConfusion e)
    | exact absurd (H 1 2) (fun e => Bool.noConfusion e)
    | exact absurd (H 2 0) (fun e => Bool.noConfusion e)
    | exact absurd (H 2 1) (fun e => Bool.noConfusion e)
    | exact absurd (H 2 2) (fun e => Bool.noConfusion e)

end LibAccThreeConst

#print axioms LibAccThreeConst.three_const
