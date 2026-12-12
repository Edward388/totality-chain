/-
  lib/QuatSym.lean — T46 shared library: relations between quaternion algebras (lib/QuatAlg), as explicit
  multiplicative maps over any commutative ring:
    swapQ      (a, b, c, d) ↦ (a, c, b, −d)      (β, α) → (α, β)
    rotQ       (a, b, c, d) ↦ (a, b, α d, c)     (α, −α β) → (α, β)
    scQ s      (a, b, c, d) ↦ (a, s b, c, s d)   (α s², β) → (α, β)
    *_mul      each map is multiplicative;  *_nrm  each map preserves the reduced norm
    split_one_left   (1, β) splits: φ ∘ swap is multiplicative into M_2
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.QuatAlgSplit

namespace LibQuatSym
open DetChain LibRing LibHamSplit LibQuatAlg LibQuatAlgSplit

variable {R : Type} (K : CRing R)

def swapQ (u : Q4 R) : Q4 R := ⟨u.a, u.c, u.b, K.neg u.d⟩
def rotQ (α : R) (u : Q4 R) : Q4 R := ⟨u.a, u.b, K.mul α u.d, u.c⟩
def scQ (s : R) (u : Q4 R) : Q4 R := ⟨u.a, K.mul s u.b, u.c, K.mul s u.d⟩

theorem swap_mul (α β : R) : ∀ u v : Q4 R,
    swapQ K (qmulAB K β α u v) = qmulAB K α β (swapQ K u) (swapQ K v)
  | ⟨a1, b1, c1, d1⟩, ⟨a2, b2, c2, d2⟩ => by
    apply q4_ext <;> (simp only [swapQ, qmulAB]; lib_ring)

theorem rot_mul (α β : R) : ∀ u v : Q4 R,
    rotQ K α (qmulAB K α (K.neg (K.mul α β)) u v) = qmulAB K α β (rotQ K α u) (rotQ K α v)
  | ⟨a1, b1, c1, d1⟩, ⟨a2, b2, c2, d2⟩ => by
    apply q4_ext <;> (simp only [rotQ, qmulAB]; lib_ring)

theorem sc_mul (α β s : R) : ∀ u v : Q4 R,
    scQ K s (qmulAB K (K.mul α (K.mul s s)) β u v) = qmulAB K α β (scQ K s u) (scQ K s v)
  | ⟨a1, b1, c1, d1⟩, ⟨a2, b2, c2, d2⟩ => by
    apply q4_ext <;> (simp only [scQ, qmulAB]; lib_ring)

theorem swap_nrm (α β : R) : ∀ u : Q4 R, nrmAB K α β (swapQ K u) = nrmAB K β α u
  | ⟨a, b, c, d⟩ => by simp only [nrmAB, swapQ]; lib_ring

theorem rot_nrm (α β : R) : ∀ u : Q4 R, nrmAB K α β (rotQ K α u) = nrmAB K α (K.neg (K.mul α β)) u
  | ⟨a, b, c, d⟩ => by simp only [nrmAB, rotQ]; lib_ring

theorem sc_nrm (α β s : R) : ∀ u : Q4 R, nrmAB K α β (scQ K s u) = nrmAB K (K.mul α (K.mul s s)) β u
  | ⟨a, b, c, d⟩ => by simp only [nrmAB, scQ]; lib_ring

/-- **(1, β) splits.** -/
theorem split_one_left (β : R) (u v : Q4 R) :
    phiAB K β K.one K.zero (swapQ K (qmulAB K K.one β u v)) =
      mmul K (phiAB K β K.one K.zero (swapQ K u)) (phiAB K β K.one K.zero (swapQ K v)) := by
  rw [swap_mul K β K.one u v]
  exact split_one K β (swapQ K u) (swapQ K v)

end LibQuatSym

#print axioms LibQuatSym.swap_mul
#print axioms LibQuatSym.rot_mul
#print axioms LibQuatSym.sc_mul
#print axioms LibQuatSym.swap_nrm
#print axioms LibQuatSym.rot_nrm
#print axioms LibQuatSym.sc_nrm
#print axioms LibQuatSym.split_one_left
