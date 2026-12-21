/-
  lib/ConjDist.lean — T46 shared library: if no smaller power of the Frobenius fixes c then its conjugates
  c, c^p, …, c^(p^(e−1)) are distinct (no zero divisors, characteristic p):
    conj_dist   (∀ d, 0 < d < e → c^(p^d) ≠ c) ⇒ Dist (conjL c e)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ConjRootsOnly

namespace LibConjDist
open DetChain LibRing LibPtFrob LibConjList

variable {R : Type} [DecidableEq R] (K : CRing R) (k : Nat) (hp : LibZp.Prime1 k) (hc : castN K (k + 1) = K.zero)

omit [DecidableEq R] in
include hp hc in
theorem conj_dist (hK : NoZD K) : ∀ (e : Nat) (c : R),
    (∀ d, 0 < d → d < e → pw K c ((k + 1) ^ d) ≠ c) → LibPoly.Dist (conjL K k c e)
  | 0, _, _ => trivial
  | e + 1, c, H => by
    refine ⟨fun b hb => ?_, conj_dist hK e (fr K k c) (fun d hd hde heq => ?_)⟩
    · match LibConjRoots.mem_conjL K k e (fr K k c) b hb with
      | ⟨j, hj, hbj⟩ =>
        rw [hbj, LibConjRoots.conj_step]
        exact H (j + 1) (Nat.succ_pos j) (Nat.succ_lt_succ hj)
    · have h1 : pw K (pw K c ((k + 1) ^ d)) (k + 1) = pw K c (k + 1) := by
        rw [LibNormFixedFp.pw_comm]; exact heq
      exact H d hd (Nat.lt_succ_of_lt hde) (LibPtFrobInj.frob_inj K k hp hc hK _ _ h1)

end LibConjDist

#print axioms LibConjDist.conj_dist
