/-
  lib/DiscNorm.lean — T46 shared library: the discriminant as a norm.  For f monic of degree m' + 1 over any
  commutative ring,  det f'(C_f) = Res_(m')(f, f')  (lib/NormResGen with g = f'; the sign ((−1)^(2m'))^(m') is 1).
    disc_norm    the identity
    demo_dn      f = x² − 2 over Int: both sides are −8, by rfl
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.NormResGen
import lib.PolyDer

namespace LibDiscNorm
open DetChain LibRing LibDet LibPoly LibSylvRes LibDetCompanion LibDetEigOps LibResSwap LibNormResGen LibPolyDer

variable {R : Type} (K : CRing R)

/-- **det f'(C_f) = Res(f, f')** for f monic. -/
theorem disc_norm (m' : Nat) (f : List R) (hf : f.length = m' + 2) (hm : cf K f (m' + 1) = K.one) :
    det K (m' + 1) (evM K (m' + 1) (comp K (m' + 1) (cf K f)) (der K f)) = det K (m' + (m' + 1)) (sylv K m' f (der K f)) := by
  rw [norm_res_gen K m' m' f (der K f) hf hm (Nat.le_of_eq (len_der K m' f hf)), sg_pw,
    show (m' + m') * m' = m' * m' + m' * m' by lib_nat, sg_add, sg_sq]
  lib_ring

theorem demo_dn : det LibInt.intR 2 (evM LibInt.intR 2 (comp LibInt.intR 2 (cf LibInt.intR [-2, 0, 1])) (der LibInt.intR [-2, 0, 1])) = -8 := by
  rfl

end LibDiscNorm

#print axioms LibDiscNorm.disc_norm
#print axioms LibDiscNorm.demo_dn
