/-
  lib/PtUComp.lean — T46 shared library: composition of Chebyshev polynomials of the second kind, as
  equalities in the polynomial ring Pt K of lib/PolyCRing:
    Ut_comp              (U_m ∘ T_(n+1)) · U_n = U_(m(n+1)+n)
    der_cheb_comp        (T_(m+1) ∘ T_(n+1))' = (m+1)(n+1) U_(m(n+1)+n)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PtChebDemo
import lib.ChebUComp

namespace LibPtUComp
open DetChain LibRing LibPoly LibSylvRes LibSylvScal LibCfMul LibCfRing LibResCoprime LibPolyNorm LibPolyCRing
  LibPolyComp LibCompLaws LibPolyEv LibPtComp LibPtDer LibPtCheb LibPtChebDemo LibChebPoly LibChebU

variable {R : Type} [DecidableEq R] (K : CRing R)

/-- **(U_m ∘ T_(n+1)) U_n = U_(m(n+1)+n) in Pt K.** -/
theorem Ut_comp (m n : Nat) : (polyR K).mul (compT K (Tt K (n + 1)) (Ut K m)) (Ut K n) = Ut K (m * (n + 1) + n) := by
  show emb K (mulP K (emb K (compP K (emb K (chT K (n + 1))).1 (emb K (chU K m)).1)).1 (emb K (chU K n)).1)
    = emb K (chU K (m * (n + 1) + n))
  exact emb_ext K _ _ (fun j => (cf_mulP_congr K _ (compP K (chT K (n + 1)) (chU K m)) _ (chU K n)
    (fun i => by
      rw [val_emb]
      exact (LibCompBridge.compP_inner K _ _ (cf_trim K _) _ i).trans (compP_ceq K _ _ _ (cf_trim K _) i))
    (val_emb K _) j).trans (LibChebUComp.u_comp K m n j))

/-- **Derivative of T_(m+1) ∘ T_(n+1).** -/
theorem der_cheb_comp (m n : Nat) :
    derT K (compT K (Tt K (n + 1)) (Tt K (m + 1)))
      = (polyR K).mul (Cp K (castN K (m + 1))) ((polyR K).mul (Cp K (castN K (n + 1))) (Ut K (m * (n + 1) + n))) := by
  rw [derT_comp, Tt_der, Tt_der, compT_mul, compT_C, ← Ut_comp]
  lib_ring

end LibPtUComp

#print axioms LibPtUComp.Ut_comp
#print axioms LibPtUComp.der_cheb_comp
