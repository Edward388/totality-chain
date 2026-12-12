/-
  lib/PtShift.lean — T46 shared library: the identity and translations under composition in the polynomial
  ring Pt K of lib/PolyCRing:
    compP_X_r            f ∘ x ≡ f, coefficientwise
    compT_X_r            compT X f = f
    shT c                x + c
    shT_inv              f(x + c) evaluated at x − c gives back f:  (f ∘ (x − c)) ∘ (x + c) = f
    derT_shT             (f(x + c))' = f'(x + c)
    evP_shT              f(x + c) at y is f(y + c)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PtPow
import lib.PtEvComp

namespace LibPtShift
open DetChain LibRing LibPoly LibSylvRes LibSylvScal LibCfMul LibResCoprime LibPolyNorm LibPolyCRing
  LibPolyComp LibCompLaws LibPolyEv LibPtComp LibPtDer LibPtPow LibPtEvComp

variable {R : Type} [DecidableEq R] (K : CRing R)

omit [DecidableEq R] in
theorem compP_X_r : ∀ f : List R, CEq K (compP K [K.zero, K.one] f) f
  | [] => fun _ => rfl
  | c :: p => fun j => by
    rw [cf_compP_cons]
    cases j with
    | zero =>
      rw [LibChebPoly.cf_mul_x0]; show K.add c K.zero = c; lib_ring
    | succ j =>
      rw [LibChebPoly.cf_mul_xs, compP_X_r p j]; show K.add K.zero (cf K p j) = cf K p j; lib_ring

theorem compT_X_r (f : Pt K) : compT K (Xp K) f = f := by
  show emb K (compP K (emb K [K.zero, K.one]).1 f.1) = f
  exact (emb_ext K _ _ (fun j => (LibCompBridge.compP_inner K _ _ (cf_trim K _) f.1 j).trans
    (compP_X_r K f.1 j))).trans (Subtype.ext f.2)

/-- x + c. -/
def shT (c : R) : Pt K := (polyR K).add (Xp K) (Cp K c)

theorem compT_shT_shT (c d : R) : compT K (shT K c) (shT K d) = shT K (K.add c d) := by
  show compT K (shT K c) ((polyR K).add (Xp K) (Cp K d)) = (polyR K).add (Xp K) (Cp K (K.add c d))
  rw [compT_add, compT_X, compT_C, Cp_add]
  show (polyR K).add ((polyR K).add (Xp K) (Cp K c)) (Cp K d) = _
  lib_ring

/-- **Translation is invertible.** -/
theorem shT_inv (c : R) (f : Pt K) : compT K (shT K c) (compT K (shT K (K.neg c)) f) = f := by
  rw [compT_assoc, compT_shT_shT, show K.add c (K.neg c) = K.zero by lib_ring]
  show compT K ((polyR K).add (Xp K) (Cp K K.zero)) f = f
  rw [Cp_zero, show (polyR K).add (Xp K) (polyR K).zero = Xp K by lib_ring, compT_X_r]

theorem derT_shT (c : R) (f : Pt K) : derT K (compT K (shT K c) f) = compT K (shT K c) (derT K f) := by
  rw [derT_comp]
  show (polyR K).mul _ (derT K ((polyR K).add (Xp K) (Cp K c))) = _
  rw [derT_add, derT_X, derT_C]
  lib_ring

theorem evP_shT (y c : R) (f : Pt K) : evP K y (compT K (shT K c) f) = evP K (K.add y c) f := by
  rw [evP_compT]
  show evP K (evP K y ((polyR K).add (Xp K) (Cp K c))) f = _
  rw [evP_add, evP_X, evP_C]

end LibPtShift

#print axioms LibPtShift.compP_X_r
#print axioms LibPtShift.compT_X_r
#print axioms LibPtShift.compT_shT_shT
#print axioms LibPtShift.shT_inv
#print axioms LibPtShift.derT_shT
#print axioms LibPtShift.evP_shT
