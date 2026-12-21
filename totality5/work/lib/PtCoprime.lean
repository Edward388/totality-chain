/-
  lib/PtCoprime.lean — T46 shared library: coprime polynomials (u f + v g = 1) in the polynomial ring Pt K
  of lib/PolyCRing:
    no_common_root       1 ≠ 0, u f + v g = 1  ⇒  f and g have no common root
    coprime_dvd          u f + v g = 1, f | g h  ⇒  f | h          (any commutative ring)
    coprime_mul          f coprime to g and to h  ⇒  f coprime to g h
    common_unit          NoZD, 1 ≠ 0, e | f, e | g, u f + v g = 1  ⇒  e is a constant unit
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PtBezout

namespace LibPtCoprime
open DetChain LibRing LibPoly LibSylvRes LibResCoprime LibPolyNorm LibPolyCRing LibPolyEv LibPtUnits LibPtBezout

variable {R : Type} [DecidableEq R] (K : CRing R)

theorem no_common_root (h10 : K.one ≠ K.zero) (u v f g : Pt K)
    (e : (polyR K).add ((polyR K).mul u f) ((polyR K).mul v g) = (polyR K).one) (a : R)
    (hf : evP K a f = K.zero) (hg : evP K a g = K.zero) : False := by
  have e1 := congrArg (evP K a) e
  rw [evP_add, evP_mul, evP_mul, evP_one, hf, hg] at e1
  exact h10 (e1.symm.trans (by lib_ring))

/-- **Euclid's lemma for coprime polynomials.** -/
theorem coprime_dvd (u v f g h : Pt K) (e : (polyR K).add ((polyR K).mul u f) ((polyR K).mul v g) = (polyR K).one)
    (hd : PDvd K f ((polyR K).mul g h)) : PDvd K f h := by
  cases hd with
  | intro c hc =>
    refine ⟨(polyR K).add ((polyR K).mul u h) ((polyR K).mul v c), ?_⟩
    have t : h = (polyR K).mul ((polyR K).add ((polyR K).mul u f) ((polyR K).mul v g)) h := by rw [e]; lib_ring
    have t2 : (polyR K).mul ((polyR K).add ((polyR K).mul u f) ((polyR K).mul v g)) h
        = (polyR K).add ((polyR K).mul ((polyR K).mul u h) f) ((polyR K).mul v ((polyR K).mul g h)) := by lib_ring
    rw [t2, hc] at t
    exact t.trans (by lib_ring)

theorem coprime_mul (u v u' v' f g h : Pt K) (e1 : (polyR K).add ((polyR K).mul u f) ((polyR K).mul v g) = (polyR K).one)
    (e2 : (polyR K).add ((polyR K).mul u' f) ((polyR K).mul v' h) = (polyR K).one) :
    (polyR K).add ((polyR K).mul ((polyR K).add ((polyR K).mul u ((polyR K).mul u' f))
      ((polyR K).add ((polyR K).mul u ((polyR K).mul v' h)) ((polyR K).mul ((polyR K).mul v g) u'))) f)
      ((polyR K).mul ((polyR K).mul v v') ((polyR K).mul g h)) = (polyR K).one := by
  have t : (polyR K).one = (polyR K).mul ((polyR K).add ((polyR K).mul u f) ((polyR K).mul v g))
      ((polyR K).add ((polyR K).mul u' f) ((polyR K).mul v' h)) := by rw [e1, e2]; lib_ring
  rw [t]; lib_ring

/-- **Common divisors of coprime polynomials are constant units.** -/
theorem common_unit (hK : NoZD K) (h10 : K.one ≠ K.zero) (u v e f g : Pt K)
    (he : (polyR K).add ((polyR K).mul u f) ((polyR K).mul v g) = (polyR K).one)
    (hf : PDvd K e f) (hg : PDvd K e g) : ∃ c d : R, e = Cp K c ∧ K.mul c d = K.one := by
  cases common_dvd K e f g u v _ hf hg he with
  | intro w hw =>
    cases unit_const K hK h10 e w hw.symm with
    | intro c h1 =>
      cases h1 with
      | intro d h2 => exact ⟨c, d, h2.1, h2.2.2⟩

end LibPtCoprime

#print axioms LibPtCoprime.no_common_root
#print axioms LibPtCoprime.coprime_dvd
#print axioms LibPtCoprime.coprime_mul
#print axioms LibPtCoprime.common_unit
