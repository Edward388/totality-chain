/-
  lib/PtUCassini.lean — T46 shared library: Cassini identities for the Chebyshev polynomials, as
  equalities in the polynomial ring Pt K of lib/PolyCRing:
    cassini_step         an abstract step: A = 2x B − C and B² − A C = k  ⇒  A² − (2x A − B) B = k
    u_cassini            U_(n+1)² − U_(n+2) U_n = 1
    t_cassini            T_(n+1)² − T_(n+2) T_n = 1 − x²
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PtUVal

namespace LibPtUCassini
open DetChain LibRing LibPoly LibSylvRes LibResCoprime LibPolyNorm LibPolyCRing LibPolyEv LibPtCheb LibPtCG

variable {R : Type} [DecidableEq R] (K : CRing R)

theorem cassini_step (A B C k : Pt K)
    (hA : A = (polyR K).add ((polyR K).mul (Xp K) ((polyR K).mul (twoT K) B)) ((polyR K).neg C))
    (ih : (polyR K).add ((polyR K).mul B B) ((polyR K).neg ((polyR K).mul A C)) = k) :
    (polyR K).add ((polyR K).mul A A) ((polyR K).neg ((polyR K).mul
      ((polyR K).add ((polyR K).mul (Xp K) ((polyR K).mul (twoT K) A)) ((polyR K).neg B)) B)) = k := by
  have hz : (polyR K).add A ((polyR K).neg ((polyR K).add ((polyR K).mul (Xp K) ((polyR K).mul (twoT K) B))
      ((polyR K).neg C))) = (polyR K).zero := by
    rw [← hA]; lib_ring
  have t : (polyR K).add ((polyR K).mul A A) ((polyR K).neg ((polyR K).mul
      ((polyR K).add ((polyR K).mul (Xp K) ((polyR K).mul (twoT K) A)) ((polyR K).neg B)) B))
      = (polyR K).add ((polyR K).add ((polyR K).mul B B) ((polyR K).neg ((polyR K).mul A C)))
        ((polyR K).mul A ((polyR K).add A ((polyR K).neg ((polyR K).add ((polyR K).mul (Xp K) ((polyR K).mul (twoT K) B))
          ((polyR K).neg C))))) := by lib_ring
  rw [t, ih, hz]; lib_ring

/-- **U_(n+1)² − U_(n+2) U_n = 1.** -/
theorem u_cassini : ∀ n : Nat,
    (polyR K).add ((polyR K).mul (Ut K (n + 1)) (Ut K (n + 1))) ((polyR K).neg ((polyR K).mul (Ut K (n + 2)) (Ut K n)))
      = (polyR K).one
  | 0 => by
    rw [Ut_rec K 0, Ut_one]
    show (polyR K).add _ ((polyR K).neg ((polyR K).mul ((polyR K).add _ ((polyR K).neg (polyR K).one)) (polyR K).one)) = _
    lib_ring
  | n + 1 => by
    rw [Ut_rec K (n + 1)]
    exact cassini_step K _ _ _ _ (Ut_rec K n) (u_cassini n)

/-- **T_(n+1)² − T_(n+2) T_n = 1 − x².** -/
theorem t_cassini : ∀ n : Nat,
    (polyR K).add ((polyR K).mul (Tt K (n + 1)) (Tt K (n + 1))) ((polyR K).neg ((polyR K).mul (Tt K (n + 2)) (Tt K n)))
      = (polyR K).add (polyR K).one ((polyR K).neg ((polyR K).mul (Xp K) (Xp K)))
  | 0 => by
    rw [Tt_rec K 0]
    show (polyR K).add ((polyR K).mul (Xp K) (Xp K)) ((polyR K).neg ((polyR K).mul ((polyR K).add
      ((polyR K).mul (Xp K) ((polyR K).mul (twoT K) (Xp K))) ((polyR K).neg (polyR K).one)) (polyR K).one)) = _
    show _ = (polyR K).add (polyR K).one ((polyR K).neg ((polyR K).mul (Xp K) (Xp K)))
    rw [show twoT K = (polyR K).add (polyR K).one (polyR K).one from rfl]
    lib_ring
  | n + 1 => by
    rw [Tt_rec K (n + 1)]
    exact cassini_step K _ _ _ _ (Tt_rec K n) (t_cassini n)

end LibPtUCassini

#print axioms LibPtUCassini.cassini_step
#print axioms LibPtUCassini.u_cassini
#print axioms LibPtUCassini.t_cassini
