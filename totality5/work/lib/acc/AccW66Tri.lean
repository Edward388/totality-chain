/-
  lib/acc/AccW66Tri.lean — T46 shared library, P vs NP cell 5' (round 1203, wall W66beta, beta = 1 branch).
  For the top alpha(c mod 3) xor [c odd]: on an additive square of gate counts with second difference 1,
    alpha_sq: alpha at the four residues has odd XOR (the parity part cancels);
    sq_edge: if the two edge residues agree, alpha differs at the corner residues; if the corners agree, alpha differs
      at the edge residues (one edge of the triangle on Z/3 per square);
    tri: a Boolean alpha cannot differ across all three edges of the triangle.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccUncSens
namespace LibAccW66Tri
open LibMod (md md_add md_lt)
open LibAccB2Walsh (par par_add)
open LibAccW66Pair (topB par_sq sq_res canc3 h3)

theorem alpha_sq (α : Nat → Bool) (c00 c10 c01 c11 : Nat) (hsq : c11 + c00 = c10 + c01)
    (h2 : xor (xor (topB α c00) (topB α c10)) (xor (topB α c01) (topB α c11)) = true) :
    xor (xor (α (md 3 c00)) (α (md 3 c10))) (xor (α (md 3 c01)) (α (md 3 c11))) = true := by
  have hp := par_sq c00 c10 c01 c11 hsq
  unfold topB at h2
  revert h2 hp
  generalize α (md 3 c00) = A; generalize α (md 3 c10) = B; generalize α (md 3 c01) = C; generalize α (md 3 c11) = D
  generalize par c00 = a; generalize par c10 = b; generalize par c01 = c; generalize par c11 = d
  cases A <;> cases B <;> cases C <;> cases D <;> cases a <;> cases b <;> cases c <;> cases d <;> intro h2 hp <;>
    first | rfl | exact Bool.noConfusion h2 | exact Bool.noConfusion hp

/-- **sq_edge.** The constraint one square puts on alpha: an edge of the triangle on Z/3. -/
theorem sq_edge (α : Nat → Bool) (c00 c10 c01 c11 : Nat) (hsq : c11 + c00 = c10 + c01)
    (h2 : xor (xor (topB α c00) (topB α c10)) (xor (topB α c01) (topB α c11)) = true) :
    (md 3 c10 = md 3 c01 → α (md 3 c00) ≠ α (md 3 c11)) ∧
    (md 3 c11 = md 3 c00 → α (md 3 c10) ≠ α (md 3 c01)) := by
  have hA := alpha_sq α c00 c10 c01 c11 hsq h2
  refine ⟨fun h e => ?_, fun h e => ?_⟩
  · rw [h, e] at hA
    revert hA
    generalize α (md 3 c11) = A; generalize α (md 3 c01) = B
    cases A <;> cases B <;> intro hA <;> exact Bool.noConfusion hA
  · rw [h, e] at hA
    revert hA
    generalize α (md 3 c00) = A; generalize α (md 3 c01) = B
    cases A <;> cases B <;> intro hA <;> exact Bool.noConfusion hA

/-- **tri.** A Boolean function cannot differ across all three edges of the triangle on Z/3. -/
theorem tri (α : Nat → Bool) (h01 : α 0 ≠ α 1) (h12 : α 1 ≠ α 2) (h02 : α 0 ≠ α 2) : False := by
  revert h01 h12 h02
  generalize α 0 = a; generalize α 1 = b; generalize α 2 = c
  cases a <;> cases b <;> cases c <;> intro h01 h12 h02 <;>
    first | exact h01 rfl | exact h12 rfl | exact h02 rfl

end LibAccW66Tri

#print axioms LibAccW66Tri.tri
#print axioms LibAccW66Tri.sq_edge
#print axioms LibAccW66Tri.alpha_sq
