/-
  lib/EvMShift.lean — T46 shared library: evaluating the Taylor shift at a matrix.
  For any n × n matrix A and t (any commutative ring), rows i < n:
    evM A (taylor t g) = evM (A + t I) g        i.e.  g(x + t) at A equals g at A + t I.
    mmul_shift_l     (A + t I) X = A X + t X   (rows < n)
    evM_taylor       the identity (induction on g; lib/NormMul evM_add, evM_mulC; lib/NormConst.evM_const)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TaylorShift
import lib.NormMul
import lib.NormConst
import lib.NormResGen

namespace LibEvMShift
open DetChain LibRing LibSum LibSemi LibMat LibDet LibPoly LibDetEigOps LibTaylorShift LibAdj

variable {R : Type} (K : CRing R) (n : Nat)

theorem mmul_shift_l (A X : Nat → Nat → R) (t : R) (i k : Nat) (hi : i < n) :
    mmul (toSemi K) n (fun a b => K.add (A a b) (K.mul t (idM K a b))) X i k
      = K.add (mmul (toSemi K) n A X i k) (K.mul t (X i k)) := by
  have e : mmul (toSemi K) n (fun a b => K.add (A a b) (K.mul t (idM K a b))) X i k
      = K.add (mmul (toSemi K) n A X i k) (K.mul t (mmul (toSemi K) n (idM K) X i k)) := by
    refine (sum_ext (toSemi K) _ (fun j => K.add (K.mul (A i j) (X j k)) (K.mul t (K.mul (idM K i j) (X j k))))
      (fun j => by show K.mul (K.add (A i j) (K.mul t (idM K i j))) (X j k) = _; lib_ring) _).trans ?_
    refine (sum_add (toSemi K) _ _ _).trans ?_
    exact congrArg (K.add _) (mul_sum (toSemi K) t _ _).symm
  rw [e, LibNormResGen.mmul_idM_l K n X i k hi]

/-- **g(x + t) at A = g at A + t I** (rows i < n). -/
theorem evM_taylor (A : Nat → Nat → R) (t : R) : ∀ (g : List R) (i k : Nat), i < n →
    evM K n A (taylor K t g) i k = evM K n (fun a b => K.add (A a b) (K.mul t (idM K a b))) g i k
  | [], _, _, _ => rfl
  | c :: g, i, k, hi => by
    show evM K n A (addP K [c] (addP K (K.zero :: taylor K t g) (mulC K t (taylor K t g)))) i k
      = K.add (K.mul c (idM K i k)) (mmul (toSemi K) n (fun a b => K.add (A a b) (K.mul t (idM K a b)))
          (evM K n (fun a b => K.add (A a b) (K.mul t (idM K a b))) g) i k)
    rw [LibNormMul.evM_add, LibNormMul.evM_add, LibNormMul.evM_mulC, LibNormConst.evM_const, mmul_shift_l K n _ _ t i k hi,
      evM_taylor A t g i k hi]
    show K.add _ (K.add (K.add (K.mul K.zero (idM K i k)) (mmul (toSemi K) n A (evM K n A (taylor K t g)) i k)) _) = _
    rw [mmul_congr_r K n A _ _ i k (fun j hj => evM_taylor A t g j k hj)]
    lib_ring

end LibEvMShift

#print axioms LibEvMShift.mmul_shift_l
#print axioms LibEvMShift.evM_taylor
