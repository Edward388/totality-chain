/-
  lang/MonicCofL — the monic cofactor of a factorization modulo M over any commutative ring, read at every point
  (LGL P2d-0, T4, K7c, MG9d-3c-3h: the cofactor of a level factor in the layer ℤ[y]/(g) is replaced by the
  quotient of a division by the monic factor). If
      h = G1 G2 + M e     (G1 = g1 ++ [1], coefficientwise)
  and h = q G1 + ρ is the division of h by G1 (lang/MonicDiv.divM, ρ of length g1.length), then every coefficient
  of ρ is a multiple of M (rem_mlt): (G2 − q) G1 = ρ − M e is a multiple of M in degrees ≥ deg G1, so G2 − q is
  (lang/MonicMult.monic_mlt), hence so is (G2 − q) G1 and ρ. At every point x
      h(x) = q(x) G1(x) + M E                                                                     (cof_ev)
  the level factorization hypothesis of lang/RootDichV with the quotient q as cofactor.
    rem_mlt, cof_ev
  Lean 4 core plus lang/MonicMult, lang/MonicDiv, lang/MonicTest, found/Mot59; proofs by hand (lib_ring), no axioms.
-/
import lang.MonicMult
import lang.MonicDiv
import lang.MonicTest
import found.Mot59
import lib.RingTac

namespace MonicCofL

open DetChain LibRing
open LibPoly (ev)
open Found.Mot57 (coef Ext)
open Found.Mot58 (addR scal mulR coef_add coef_scal)
open MonicMult (Mlt mlt_add mlt_mul_l mlt_neg mlt_sub mlt_zero)

section
variable {R : Type} (K : CRing R)

/-- **the remainder of h by the monic G1 has all coefficients multiples of M.** -/
theorem rem_mlt (M : R) (g1 G2 e h : List R)
    (hh : Ext K h (addR K (mulR K (g1 ++ [K.one]) G2) (scal K M e))) :
    ∀ i, Mlt K M (coef K (MonicDiv.divM K g1 h).2 i) := by
  have hd := MonicDiv.divM_ext K g1 h
  -- coefficient i of (G2 − q) G1 is ρ_i − M e_i
  have key : ∀ i, coef K (mulR K (addR K G2 (scal K (K.neg K.one) (MonicDiv.divM K g1 h).1)) (g1 ++ [K.one])) i
      = K.add (coef K (MonicDiv.divM K g1 h).2 i) (K.neg (K.mul M (coef K e i))) := fun i => by
    have e1 := Found.Mot59.add_mul K (g1 ++ [K.one]) G2 (scal K (K.neg K.one) (MonicDiv.divM K g1 h).1) i
    have e2 := Found.Mot59.scal_mul' K (K.neg K.one) (g1 ++ [K.one]) (MonicDiv.divM K g1 h).1 i
    have e3 := Found.Mot59.mul_comm' K G2 (g1 ++ [K.one]) i
    have h1 := hh i
    have h2 := hd i
    rw [coef_scal] at e2
    rw [coef_add, coef_scal] at h1
    rw [coef_add] at h2
    rw [e1, coef_add, e2, e3]
    have h3 : coef K (mulR K (g1 ++ [K.one]) G2) i
        = K.add (K.add (coef K (mulR K (MonicDiv.divM K g1 h).1 (g1 ++ [K.one])) i) (coef K (MonicDiv.divM K g1 h).2 i))
          (K.neg (K.mul M (coef K e i))) := by
      rw [← h2, h1]
      lib_ring
    rw [h3]
    lib_ring
  have hhigh : ∀ i, g1.length ≤ i →
      Mlt K M (coef K (mulR K (addR K G2 (scal K (K.neg K.one) (MonicDiv.divM K g1 h).1)) (g1 ++ [K.one])) i) :=
    fun i hi => by
      have hl : (MonicDiv.divM K g1 h).2.length ≤ i := by
        rw [MonicDiv.divM_len K g1 h]
        exact hi
      rw [key i, MonicTest.coef_ge K (MonicDiv.divM K g1 h).2 i hl]
      exact mlt_add K M _ _ (mlt_zero K M) (mlt_neg K M _ ⟨coef K e i, rfl⟩)
  have hD := MonicMult.monic_mlt K M g1 _ hhigh
  have hDG := MonicMult.mul_mlt_l K M (g1 ++ [K.one]) _ hD
  intro i
  have h5 : Mlt K M (K.add (coef K (MonicDiv.divM K g1 h).2 i) (K.neg (K.mul M (coef K e i)))) := by
    rw [← key i]
    exact hDG i
  exact mlt_sub K M _ _ h5 (mlt_neg K M _ ⟨coef K e i, rfl⟩)

/-- **at every point h(x) = q(x) G1(x) + M E.** -/
theorem cof_ev (M x : R) (g1 G2 e h : List R)
    (hh : Ext K h (addR K (mulR K (g1 ++ [K.one]) G2) (scal K M e))) :
    Exists fun E : R => ev K h x = K.add (K.mul (ev K (MonicDiv.divM K g1 h).1 x) (ev K (g1 ++ [K.one]) x)) (K.mul M E) :=
  match MonicMult.ev_mlt K M x _ (rem_mlt K M g1 G2 e h hh) with
  | ⟨E, hE⟩ => ⟨E, by
      rw [MonicDiv.ev_ext K x h _ (MonicDiv.divM_ext K g1 h), MonicDiv.ev_addR, MonicDiv.ev_mulR, hE]⟩

end

end MonicCofL

#print axioms MonicCofL.rem_mlt
#print axioms MonicCofL.cof_ev
