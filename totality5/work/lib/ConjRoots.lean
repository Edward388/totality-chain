/-
  lib/ConjRoots.lean — T46 shared library: the members of the conjugate list and the roots of P_c:
    mem_conjL     a ∈ conjL c e ⇒ ∃ j < e, a = c^(p^j)
    conj_mem      j < e ⇒ c^(p^j) ∈ conjL c e
    root_conj     j < e ⇒ P_c(c^(p^j)) = 0
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ConjPolyFix

namespace LibConjRoots
open DetChain LibRing LibPtFrob LibConjList LibConjPoly

variable {R : Type} [DecidableEq R] (K : CRing R) (k : Nat)

omit [DecidableEq R] in
theorem conj_step (c : R) (j : Nat) : pw K (fr K k c) ((k + 1) ^ j) = pw K c ((k + 1) ^ (j + 1)) := by
  rw [LibPtFrobIter.pw_succ', LibEuler.pw_mul_r]; rfl

omit [DecidableEq R] in
theorem mem_conjL : ∀ (e : Nat) (c a : R), a ∈ conjL K k c e → ∃ j, j < e ∧ a = pw K c ((k + 1) ^ j)
  | 0, _, _, h => nomatch h
  | e + 1, c, a, h => by
    cases h with
    | head => exact ⟨0, Nat.succ_pos e, (LibPtFrobRoot.pw_one K c).symm⟩
    | tail _ h' =>
      match mem_conjL e (fr K k c) a h' with
      | ⟨j, hj, ha⟩ => exact ⟨j + 1, Nat.succ_lt_succ hj, by rw [ha, conj_step]⟩

omit [DecidableEq R] in
theorem conj_mem : ∀ (e : Nat) (c : R) (j : Nat), j < e → pw K c ((k + 1) ^ j) ∈ conjL K k c e
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | e + 1, c, 0, _ => by rw [show (k + 1) ^ 0 = 1 from rfl, LibPtFrobRoot.pw_one]; exact List.Mem.head _
  | e + 1, c, j + 1, h => by
    rw [← conj_step]; exact List.Mem.tail _ (conj_mem e (fr K k c) j (Nat.lt_of_succ_lt_succ h))

theorem root_conj (c : R) (e j : Nat) (h : j < e) : LibPolyEv.evP K (pw K c ((k + 1) ^ j)) (conjP K k c e) = K.zero :=
  LibPtRoots.evP_prodLin K _ _ (conj_mem K k e c j h)

end LibConjRoots

#print axioms LibConjRoots.conj_step
#print axioms LibConjRoots.mem_conjL
#print axioms LibConjRoots.conj_mem
#print axioms LibConjRoots.root_conj
