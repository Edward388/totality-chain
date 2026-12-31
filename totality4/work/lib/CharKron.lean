/-
  lib/CharKron.lean — T46 shared library, cycle 739 (G635): similarity invariance of Kronecker product coefficients.

    mmul3_map    ι (PAQ)_{ij} = (ιP·ιA·ιQ)_{ij}
    imx_congr    equal entries give equal imx
    c_kron_sim   PQ = I, P'Q' = I ⇒ c_k(fl(PAQ ⊗ P'BQ')) = c_k(fl(A⊗B))   (any k)
  Lean 4 core only, no axioms.
-/
import lib.CharTransfer
import lib.KronSim

namespace LibCharKron
open DetChain LibRing LibSum LibDet LibTPoly LibTPChar LibKron LibKronDetGen

variable {R : Type} (K : CRing R)

theorem mmul3_map (N n : Nat) (P A Q : LibMat.Mat R) (i j : Nat) :
    iota K N (LibMat.mmul (toSemi K) n (LibMat.mmul (toSemi K) n P A) Q i j)
      = LibMat.mmul (toSemi (tpR K N)) n (LibMat.mmul (toSemi (tpR K N)) n (fun a b => iota K N (P a b)) (fun a b => iota K N (A a b)))
          (fun a b => iota K N (Q a b)) i j := by
  rw [LibCharSim.mmul_map K N n (LibMat.mmul (toSemi K) n P A) Q i j]
  show sum (toSemi (tpR K N)) (fun l => (tpR K N).mul (iota K N (LibMat.mmul (toSemi K) n P A i l)) (iota K N (Q l j))) (rng n) = _
  apply sum_ext (toSemi (tpR K N)); intro l
  rw [LibCharSim.mmul_map K N n P A i l]; rfl

/-- **Similarity invariance of Kronecker product coefficients.** -/
theorem c_kron_sim (n' m' k : Nat) (A P Q B P' Q' : LibMat.Mat R)
    (hPQ : ∀ i j, i < n' + 1 → j < n' + 1 → LibMat.mmul (toSemi K) (n' + 1) P Q i j = idM K i j)
    (hPQ' : ∀ i j, i < m' + 1 → j < m' + 1 → LibMat.mmul (toSemi K) (m' + 1) P' Q' i j = idM K i j) :
    LibCharPolyC.c K k ((m' + 1) * (n' + 1)) (fl (m' + 1) (kron K (LibMat.mmul (toSemi K) (n' + 1) (LibMat.mmul (toSemi K) (n' + 1) P A) Q)
        (LibMat.mmul (toSemi K) (m' + 1) (LibMat.mmul (toSemi K) (m' + 1) P' B) Q')))
      = LibCharPolyC.c K k ((m' + 1) * (n' + 1)) (fl (m' + 1) (kron K A B)) := by
  cases Nat.lt_or_ge k ((m' + 1) * (n' + 1) + 1) with
  | inr hk => exact (LibCoefMult.c_vanish K _ _ k hk).trans (LibCoefMult.c_vanish K _ _ k hk).symm
  | inl hk =>
    apply LibCharTransfer.c_transfer K _ k hk
    let T := tpR K k
    have hPQT : ∀ i j, i < n' + 1 → j < n' + 1 → LibMat.mmul (toSemi T) (n' + 1) (fun a b => iota K k (P a b)) (fun a b => iota K k (Q a b)) i j = idM T i j :=
      fun i j hi hj => by
        rw [← LibCharSim.mmul_map K k (n' + 1) P Q i j, hPQ i j hi hj]
        exact LibDetHom.idM_map K T (iota K k) (iota_add K k) (iota_mul K k) (iota_neg K k) (iota_zero K k) (iota_one K k) i j
    have hPQT' : ∀ i j, i < m' + 1 → j < m' + 1 → LibMat.mmul (toSemi T) (m' + 1) (fun a b => iota K k (P' a b)) (fun a b => iota K k (Q' a b)) i j = idM T i j :=
      fun i j hi hj => by
        rw [← LibCharSim.mmul_map K k (m' + 1) P' Q' i j, hPQ' i j hi hj]
        exact LibDetHom.idM_map K T (iota K k) (iota_add K k) (iota_mul K k) (iota_neg K k) (iota_zero K k) (iota_one K k) i j
    have hs := LibKronSim.sim_tensor T n' m' (fun a b => iota K k (A a b)) (fun a b => iota K k (P a b)) (fun a b => iota K k (Q a b))
      (fun a b => iota K k (B a b)) (fun a b => iota K k (P' a b)) (fun a b => iota K k (Q' a b)) hPQT hPQT' (X K k)
    refine Eq.trans (det_ext T _ _ _ (fun p q _ _ => ?_)) (hs.trans (det_ext T _ _ _ (fun p q _ _ => ?_)))
    · show T.add (idM T p q) (T.neg (T.mul (X K k) (iota K k (K.mul _ _)))) = T.add (idM T p q) (T.neg (T.mul (X K k) (T.mul _ _)))
      rw [iota_mul K k, mmul3_map K k (n' + 1) P A Q, mmul3_map K k (m' + 1) P' B Q']
    · show T.add (idM T p q) (T.neg (T.mul (X K k) (T.mul _ _))) = T.add (idM T p q) (T.neg (T.mul (X K k) (iota K k (K.mul _ _))))
      rw [iota_mul K k]

end LibCharKron

#print axioms LibCharKron.c_kron_sim

#print axioms LibCharKron.mmul3_map
