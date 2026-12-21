/-
  lib/PtDivUnit.lean — T46 shared library: division with remainder by a polynomial whose top coefficient is
  a unit, in the polynomial ring Pt K of lib/PolyCRing (reduced to the monic case by scaling with the
  inverse of the top coefficient):
    unit_scale_monic     top coefficient u, u v = 1  ⇒  v g is monic of the same degree
    div_unit             f = q g + r with deg r < deg g
    div_unit_unique      1 ≠ 0: the quotient and remainder are unique
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PtDivDemo

namespace LibPtDivUnit
open DetChain LibRing LibPoly LibSylvRes LibResCoprime LibPolyNorm LibPolyCRing LibPolyEv LibPtDivMonic
  LibPtDivUnique LibPtChebDemo

variable {R : Type} [DecidableEq R] (K : CRing R)

theorem unit_scale_monic (g : Pt K) (d : Nat) (u v : R) (huv : K.mul u v = K.one) (hgu : cf K g.1 d = u)
    (hg0 : ∀ j, d < j → cf K g.1 j = K.zero) :
    cf K ((polyR K).mul (Cp K v) g).1 d = K.one ∧ ∀ j, d < j → cf K ((polyR K).mul (Cp K v) g).1 j = K.zero := by
  refine ⟨?_, fun j hj => ?_⟩
  · rw [cf_CmulT, hgu, ← huv]; lib_ring
  · rw [cf_CmulT, hg0 j hj]; lib_ring

/-- **Division by a polynomial with unit top coefficient.** -/
theorem div_unit (g : Pt K) (d : Nat) (u v : R) (huv : K.mul u v = K.one) (hgu : cf K g.1 d = u)
    (hg0 : ∀ j, d < j → cf K g.1 j = K.zero) (f : Pt K) :
    ∃ q r : Pt K, f = (polyR K).add ((polyR K).mul q g) r ∧ Small K d r := by
  have hm := unit_scale_monic K g d u v huv hgu hg0
  cases div_monic K _ d hm.1 hm.2 f with
  | intro q hq =>
    cases hq with
    | intro r hr =>
      exact ⟨(polyR K).mul q (Cp K v), r, hr.1.trans (by lib_ring), hr.2⟩

theorem div_unit_unique (h10 : K.one ≠ K.zero) (g : Pt K) (d : Nat) (u v : R) (huv : K.mul u v = K.one)
    (hgu : cf K g.1 d = u) (hg0 : ∀ j, d < j → cf K g.1 j = K.zero) (q1 r1 q2 r2 : Pt K)
    (h1 : Small K d r1) (h2 : Small K d r2)
    (e : (polyR K).add ((polyR K).mul q1 g) r1 = (polyR K).add ((polyR K).mul q2 g) r2) : q1 = q2 ∧ r1 = r2 := by
  have hm := unit_scale_monic K g d u v huv hgu hg0
  have hg : g = (polyR K).mul (Cp K u) ((polyR K).mul (Cp K v) g) := by
    have t : (polyR K).mul (Cp K u) ((polyR K).mul (Cp K v) g) = (polyR K).mul ((polyR K).mul (Cp K u) (Cp K v)) g := by
      lib_ring
    rw [t, Cp_mul, huv]; show g = (polyR K).mul (polyR K).one g; lib_ring
  have e' : (polyR K).add ((polyR K).mul ((polyR K).mul q1 (Cp K u)) ((polyR K).mul (Cp K v) g)) r1
      = (polyR K).add ((polyR K).mul ((polyR K).mul q2 (Cp K u)) ((polyR K).mul (Cp K v) g)) r2 := by
    rw [hg] at e; exact (by lib_ring : _ = _).trans (e.trans (by lib_ring))
  have hu := div_unique K h10 _ d hm.1 hm.2 _ r1 _ r2 h1 h2 e'
  refine ⟨?_, hu.2⟩
  have t1 : q1 = (polyR K).mul ((polyR K).mul q1 (Cp K u)) (Cp K v) := by
    have t : (polyR K).mul ((polyR K).mul q1 (Cp K u)) (Cp K v) = (polyR K).mul q1 ((polyR K).mul (Cp K u) (Cp K v)) := by
      lib_ring
    rw [t, Cp_mul, huv]; show q1 = (polyR K).mul q1 (polyR K).one; lib_ring
  have t2 : q2 = (polyR K).mul ((polyR K).mul q2 (Cp K u)) (Cp K v) := by
    have t : (polyR K).mul ((polyR K).mul q2 (Cp K u)) (Cp K v) = (polyR K).mul q2 ((polyR K).mul (Cp K u) (Cp K v)) := by
      lib_ring
    rw [t, Cp_mul, huv]; show q2 = (polyR K).mul q2 (polyR K).one; lib_ring
  rw [t1, t2, hu.1]

end LibPtDivUnit

#print axioms LibPtDivUnit.unit_scale_monic
#print axioms LibPtDivUnit.div_unit
#print axioms LibPtDivUnit.div_unit_unique
