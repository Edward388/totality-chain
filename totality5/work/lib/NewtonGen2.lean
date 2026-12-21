/-
  lib/NewtonGen2.lean — T46 shared library, cycle 614 (G346): Newton identity k = 2 for general n.

  any commutative ring, M any n×n, e₂ = CharQuad.e2 (sum of principal 2×2 minors):
    trmm_succ   tr_{n+1}(MM) = M₀₀² + 2 Σ_t M₀,ₜ₊₁Mₜ₊₁,₀ + tr_n((sh M)(sh M))
    newton2     tr(M²) = (tr M)² − 2 e₂(M)        (all n)
  Lean 4 core only, no axioms.
-/
import lib.CharQuad

namespace LibNewtonGen2
open DetChain LibRing LibSum LibSemi LibMat LibCharQuad

variable {R : Type} (K : CRing R)

theorem trmm_succ (n : Nat) (M : Nat → Nat → R) :
    trace (toSemi K) (n + 1) (mmul (toSemi K) (n + 1) M M)
      = K.add (K.add (K.mul (M 0 0) (M 0 0)) (K.mul (K.add K.one K.one) (sum (toSemi K) (fun t => K.mul (M 0 (t + 1)) (M (t + 1) 0)) (rng n))))
          (trace (toSemi K) n (mmul (toSemi K) n (sh M) (sh M))) := by
  show sum (toSemi K) (fun i => sum (toSemi K) (fun l => K.mul (M i l) (M l i)) (rng (n + 1))) (rng (n + 1)) = _
  rw [LibDetKernel.sum_split0, LibDetKernel.sum_split0 K n (fun l => K.mul (M 0 l) (M l 0))]
  have hr : sum (toSemi K) (fun t => sum (toSemi K) (fun l => K.mul (M (t + 1) l) (M l (t + 1))) (rng (n + 1))) (rng n)
      = K.add (sum (toSemi K) (fun t => K.mul (M 0 (t + 1)) (M (t + 1) 0)) (rng n)) (trace (toSemi K) n (mmul (toSemi K) n (sh M) (sh M))) := by
    refine Eq.trans (sum_ext (toSemi K) _ (fun t => K.add (K.mul (M 0 (t + 1)) (M (t + 1) 0))
      (sum (toSemi K) (fun s => K.mul (M (t + 1) (s + 1)) (M (s + 1) (t + 1))) (rng n))) (fun t => by
        rw [LibDetKernel.sum_split0 K n (fun l => K.mul (M (t + 1) l) (M l (t + 1)))]
        generalize sum (toSemi K) (fun s => K.mul (M (t + 1) (s + 1)) (M (s + 1) (t + 1))) (rng n) = Z
        show K.add (K.mul (M (t + 1) 0) (M 0 (t + 1))) Z = _
        generalize M (t + 1) 0 = a; generalize M 0 (t + 1) = b; lib_ring) _) ?_
    exact LibSum.sum_add (toSemi K) _ _ _
  rw [hr]
  generalize sum (toSemi K) (fun t => K.mul (M 0 (t + 1)) (M (t + 1) 0)) (rng n) = S
  generalize trace (toSemi K) n (mmul (toSemi K) n (sh M) (sh M)) = T
  show K.add (K.add (K.mul (M 0 0) (M 0 0)) S) (K.add S T) = _
  generalize M 0 0 = m
  lib_ring

/-- **tr(MM) = (tr M)² − 2e₂(M)** (all n). -/
theorem newton2 : ∀ (n : Nat) (M : Nat → Nat → R),
    trace (toSemi K) n (mmul (toSemi K) n M M)
      = K.add (K.mul (trace (toSemi K) n M) (trace (toSemi K) n M)) (K.neg (K.mul (K.add K.one K.one) (e2 K n M)))
  | 0, _ => by show K.zero = K.add (K.mul K.zero K.zero) (K.neg (K.mul (K.add K.one K.one) K.zero)); lib_ring
  | n + 1, M => by
    rw [trmm_succ, newton2 n (sh M)]
    have etr : trace (toSemi K) (n + 1) M = K.add (M 0 0) (trace (toSemi K) n (sh M)) := LibDetKernel.sum_split0 K n _
    rw [etr]
    show _ = K.add _ (K.neg (K.mul (K.add K.one K.one) (K.add (K.add (e2 K n (sh M)) (K.mul (M 0 0) (trace (toSemi K) n (sh M))))
      (K.neg (sum (toSemi K) (fun t => K.mul (M 0 (t + 1)) (M (t + 1) 0)) (rng n))))))
    generalize e2 K n (sh M) = E; generalize trace (toSemi K) n (sh M) = T
    generalize sum (toSemi K) (fun t => K.mul (M 0 (t + 1)) (M (t + 1) 0)) (rng n) = S
    generalize M 0 0 = m
    lib_ring

end LibNewtonGen2

#print axioms LibNewtonGen2.trmm_succ
#print axioms LibNewtonGen2.newton2
