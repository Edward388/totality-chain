/-
  lib/DiscScal.lean — T46 shared library: scaling the polynomial scales Res(f, f') (any commutative ring).
    der_mulC       (c f)' = c f'  coefficientwise
    disc_scal      Res_n(c f, (c f)') = c^m · c^n · Res_n(f, f')   (Sylvester size n + m; for deg f = m, n = m − 1
                   this is c^(2m−1))
  From lib/SylvScal (res_scal_f, res_scal_g) and lib/ResRepeated.sylv_ceq.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ResRepeated

namespace LibDiscScal
open DetChain LibRing LibDet LibPoly LibSylvRes LibPolyDer LibDerMul LibSylvScal LibResCoprime

variable {R : Type} (K : CRing R)

theorem der_mulC (c : R) (f : List R) : CEq K (der K (mulC K c f)) (mulC K c (der K f)) := fun T => by
  rw [cf_der, cf_mulC, cf_mulC, cf_der]; lib_ring

/-- **Res(c f, (c f)') = c^m c^n Res(f, f').** -/
theorem disc_scal (n m : Nat) (f : List R) (c : R) :
    det K (n + m) (sylv K n (mulC K c f) (der K (mulC K c f)))
      = K.mul (pw K c m) (K.mul (pw K c n) (det K (n + m) (sylv K n f (der K f)))) := by
  rw [det_ext K _ _ _ (fun i k _ _ => LibResRepeated.sylv_ceq K n _ _ _ (der_mulC K c f) i k), res_scal_g, res_scal_f]

theorem demo_ds : det LibInt.intR (1 + 2) (sylv LibInt.intR 1 [-6, 0, 3] (der LibInt.intR [-6, 0, 3])) = -216 := by rfl

end LibDiscScal

#print axioms LibDiscScal.der_mulC
#print axioms LibDiscScal.disc_scal
#print axioms LibDiscScal.demo_ds
