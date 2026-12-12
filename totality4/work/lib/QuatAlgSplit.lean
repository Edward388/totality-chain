/-
  lib/QuatAlgSplit.lean — T46 shared library: (α, β) splits when β is a norm x² − α y² from R[√α]
  (lib/QuatAlg; an identity in a, b, c, d, α, x, y):
    phiAB α x y u     a I + b [[0, α], [1, 0]] + c [[x, −α y], [y, −x]] + d [[α y, −α x], [x, −α y]]
    phiAB_mul         φ(u v) = φ(u) φ(v) in (α, x² − α y²)
    det_phiAB         det φ(u) = N(u)
    phiAB_conj        φ(ū) = adj φ(u)
    tr_phiAB          tr φ(u) = 2a
    split_one, split_neg   (α, 1) and (α, −α) split (x = 1, y = 0 and x = 0, y = 1)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.QuatAlg

namespace LibQuatAlgSplit
open DetChain LibRing LibHamSplit LibHamSplitInj LibHamSL2 LibQuatAlg

variable {R : Type} (K : CRing R)

def phiAB (α x y : R) (u : Q4 R) : M2 R :=
  ⟨K.add u.a (K.add (K.mul u.c x) (K.mul u.d (K.mul α y))),
   K.add (K.mul α u.b) (K.add (K.neg (K.mul u.c (K.mul α y))) (K.neg (K.mul u.d (K.mul α x)))),
   K.add u.b (K.add (K.mul u.c y) (K.mul u.d x)),
   K.add u.a (K.neg (K.add (K.mul u.c x) (K.mul u.d (K.mul α y))))⟩

def nb (α x y : R) : R := K.add (K.mul x x) (K.neg (K.mul α (K.mul y y)))

theorem phiAB_mul (α x y : R) : ∀ u v : Q4 R,
    phiAB K α x y (qmulAB K α (nb K α x y) u v) = mmul K (phiAB K α x y u) (phiAB K α x y v)
  | ⟨a1, b1, c1, d1⟩, ⟨a2, b2, c2, d2⟩ => by
    apply m2_ext <;> (simp only [phiAB, qmulAB, mmul, nb]; lib_ring)

theorem det_phiAB (α x y : R) : ∀ u : Q4 R, LibHamSplit.det2 K (phiAB K α x y u) = nrmAB K α (nb K α x y) u
  | ⟨a, b, c, d⟩ => by
    simp only [LibHamSplit.det2, phiAB, nrmAB, nb]; lib_ring

theorem phiAB_conj (α x y : R) : ∀ u : Q4 R, phiAB K α x y (hconj K u) = adj2 K (phiAB K α x y u)
  | ⟨a, b, c, d⟩ => by
    apply m2_ext <;> (simp only [phiAB, hconj, adj2]; lib_ring)

theorem tr_phiAB (α x y : R) : ∀ u : Q4 R, tr2 K (phiAB K α x y u) = K.add u.a u.a
  | ⟨a, b, c, d⟩ => by
    simp only [tr2, phiAB]; lib_ring

theorem split_one (α : R) (u v : Q4 R) :
    phiAB K α K.one K.zero (qmulAB K α K.one u v) = mmul K (phiAB K α K.one K.zero u) (phiAB K α K.one K.zero v) := by
  have e : nb K α K.one K.zero = K.one := by simp only [nb]; lib_ring
  have h := phiAB_mul K α K.one K.zero u v
  rw [e] at h; exact h

theorem split_neg (α : R) (u v : Q4 R) :
    phiAB K α K.zero K.one (qmulAB K α (K.neg α) u v) = mmul K (phiAB K α K.zero K.one u) (phiAB K α K.zero K.one v) := by
  have e : nb K α K.zero K.one = K.neg α := by simp only [nb]; lib_ring
  have h := phiAB_mul K α K.zero K.one u v
  rw [e] at h; exact h

end LibQuatAlgSplit

#print axioms LibQuatAlgSplit.phiAB_mul
#print axioms LibQuatAlgSplit.det_phiAB
#print axioms LibQuatAlgSplit.phiAB_conj
#print axioms LibQuatAlgSplit.tr_phiAB
#print axioms LibQuatAlgSplit.split_one
#print axioms LibQuatAlgSplit.split_neg
