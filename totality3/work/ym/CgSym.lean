/-
  ym/CgSym — T45C-CL1-G-b step 5b: the SU(2) Clebsch–Gordan count is symmetric in its outer indices,
      cg(j, k, n) = cg(n, k, j)
  (Frobenius reciprocity for the real representations of SU(2)), from the closed form cg(j, k, n) =
  ind(min(j, n) + 1, |j − n|, k) of ym/CgFast.  So the sum over an input index equals the sum over the output index,
  and the dimension identity of ym/CgDim gives the input-sum form used by ym/FusionCone:
      Σ_{i<N} (i + 1) cg(i, j, k) = (j + 1)(k + 1)     (k + j < N).
    mn_comm     min is symmetric
    cg_sym      the symmetry above
    wsum_ext    weighted sums of pointwise equal functions
    cg_dim_in   the input-sum dimension identity
  Lean 4 core only, no axioms.
-/
import ym.CgFast
import ym.CgDim
import ym.L1Full

namespace CgSym

open SU2Haar Fusion CgSplit CgFast

theorem mn_comm : ∀ j n, mn j n = mn n j
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | _ + 1, 0 => rfl
  | j + 1, n + 1 => by show mn j n + 1 = mn n j + 1; rw [mn_comm j n]

theorem cg_sym (j k n : Nat) : cg j k n = cg n k j := by
  rw [cg_ind, cg_ind, mn_comm j n, L1Full.dist_symm j n]

theorem wsum_ext (f g : Nat → Nat) (h : ∀ i, f i = g i) : ∀ N, CgDim.wsum f N = CgDim.wsum g N
  | 0 => rfl
  | N + 1 => by
    show CgDim.wsum f N + (N + 1) * f N = CgDim.wsum g N + (N + 1) * g N
    rw [wsum_ext f g h N, h N]

theorem cg_dim_in (j k N : Nat) (h : k + j < N) :
    CgDim.wsum (fun i => cg i j k) N = (j + 1) * (k + 1) := by
  rw [wsum_ext _ (cg k j) (fun i => cg_sym i j k) N, CgDim.cg_dim k j N h]
  lib_nat

end CgSym

#print axioms CgSym.mn_comm
#print axioms CgSym.cg_sym
#print axioms CgSym.wsum_ext
#print axioms CgSym.cg_dim_in
