/-
  lib/PermConj.lean — T46 shared library, cycle 473 (G128b2): permuting rows and columns by the same permutation preserves the determinant.

  Any commutative ring, σ, τ : mutually inverse bijections on {0..N−1}:
    pm σ             permutation matrix P_{rs} = [s = σ r]
    pmp              (P M Pᵀ)_{rs} = M (σ r) (σ s)                (r, s < N)
    ppt              P Pᵀ = I                                     (r, s < N)
    det_pm_sq        (det P)² = 1
    det_conj         det (M (σ ·) (σ ·)) = det M
  (DetMul.det_mul, DetTrans.det_trans.)
  Lean 4 core only, no axioms.
-/
import lib.Sym3Euler

namespace LibPermConj
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet

variable {R : Type} (K : CRing R) (N : Nat) (σ τ : Nat → Nat)
  (hσ : ∀ r, r < N → σ r < N) (hτ : ∀ r, r < N → τ r < N)
  (hστ : ∀ r, r < N → σ (τ r) = r) (hτσ : ∀ r, r < N → τ (σ r) = r)

def pm : Nat → Nat → R := fun r s => indK (toSemi K) (decide (s = σ r))

include hσ in
theorem pmp (M : Nat → Nat → R) (r s : Nat) (hr : r < N) (hs : s < N) :
    mmul (toSemi K) N (mmul (toSemi K) N (pm K σ) M) (LibMat.trans (pm K σ)) r s = M (σ r) (σ s) := by
  have h1 : ∀ b, mmul (toSemi K) N (pm K σ) M r b = M (σ r) b := fun b =>
    LibDetKernel.pick_rng K N (σ r) (hσ r hr) (fun a => M a b)
  show sum (toSemi K) (fun b => K.mul (mmul (toSemi K) N (pm K σ) M r b) (indK (toSemi K) (decide (b = σ s)))) (rng N) = _
  rw [sum_ext (toSemi K) _ (fun b => K.mul (indK (toSemi K) (decide (b = σ s))) (M (σ r) b)) (fun b => by
    rw [h1 b]; exact K.mul_comm _ _)]
  exact LibDetKernel.pick_rng K N (σ s) (hσ s hs) _

include hσ hτσ in
theorem ppt (r s : Nat) (hr : r < N) (hs : s < N) :
    mmul (toSemi K) N (pm K σ) (LibMat.trans (pm K σ)) r s = idM K r s := by
  show sum (toSemi K) (fun a => K.mul (indK (toSemi K) (decide (a = σ r))) (indK (toSemi K) (decide (a = σ s)))) (rng N) = _
  rw [LibDetKernel.pick_rng K N (σ r) (hσ r hr) (fun a => indK (toSemi K) (decide (a = σ s)))]
  show indK (toSemi K) (decide (σ r = σ s)) = indK (toSemi K) (decide (r = s))
  rw [LibGS.decide_congr (p := σ r = σ s) (q := r = s)
    (fun e => by rw [← hτσ r hr, ← hτσ s hs, e]) (fun e => by rw [e])]

include hσ hτσ in
theorem det_pm_sq : K.mul (det K N (pm K σ)) (det K N (pm K σ)) = K.one := by
  have e1 : det K N (mmul (toSemi K) N (pm K σ) (LibMat.trans (pm K σ))) = K.mul (det K N (pm K σ)) (det K N (pm K σ)) := by
    refine Eq.trans (LibDetMul.det_mul K N (pm K σ) (LibMat.trans (pm K σ))) ?_
    rw [LibDetTrans.det_trans]
  rw [← e1]
  refine Eq.trans (det_ext K N _ (idM K) (fun r s hr hs => ppt K N σ τ hσ hτσ r s hr hs)) ?_
  exact det_ident K N

include hσ hτσ in
/-- **det (M(σr, σs)) = det M.** -/
theorem det_conj (M : Nat → Nat → R) : det K N (fun r s => M (σ r) (σ s)) = det K N M := by
  have e1 : det K N (fun r s => M (σ r) (σ s)) = det K N (mmul (toSemi K) N (mmul (toSemi K) N (pm K σ) M) (LibMat.trans (pm K σ))) :=
    det_ext K N _ _ (fun r s hr hs => (pmp K N σ hσ M r s hr hs).symm)
  rw [e1]
  refine Eq.trans (LibDetMul.det_mul K N (mmul (toSemi K) N (pm K σ) M) (LibMat.trans (pm K σ))) ?_
  rw [LibDetTrans.det_trans]
  refine Eq.trans (congrArg (fun z => K.mul z (det K N (pm K σ))) (LibDetMul.det_mul K N (pm K σ) M)) ?_
  rw [show K.mul (K.mul (det K N (pm K σ)) (det K N M)) (det K N (pm K σ))
      = K.mul (det K N M) (K.mul (det K N (pm K σ)) (det K N (pm K σ))) by lib_ring, det_pm_sq K N σ τ hσ hτσ]
  lib_ring

end LibPermConj

#print axioms LibPermConj.pmp
#print axioms LibPermConj.ppt
#print axioms LibPermConj.det_pm_sq
#print axioms LibPermConj.det_conj
