/-
  lib/CharSim.lean — T46 shared library, cycle 737 (G632): similarity invariance of characteristic polynomial coefficients (any k, n).

    mmul_map   ι (PM)_{ij} = (ιP · ιM)_{ij}
    c_sim      PQ = I (n×n) ⇒ c_k(P M Q) = c_k(M)
  (apply SimInv.det_sim in the truncated polynomial ring R[x]/(x^{k+1}) and read off coefficients with TPChar.coeff_char.)
  Lean 4 core only, no axioms.
-/
import lib.TPChar
import lib.SimInv
import lib.PrincMinor
import lib.CoefMult

namespace LibCharSim
open DetChain LibRing LibSum LibDet LibTPoly LibTPChar

variable {R : Type} (K : CRing R)

theorem mmul_map (N n : Nat) (A B : LibMat.Mat R) (i j : Nat) :
    iota K N (LibMat.mmul (toSemi K) n A B i j)
      = LibMat.mmul (toSemi (tpR K N)) n (fun a b => iota K N (A a b)) (fun a b => iota K N (B a b)) i j := by
  show iota K N (sum (toSemi K) (fun l => K.mul (A i l) (B l j)) (rng n))
    = sum (toSemi (tpR K N)) (fun l => (tpR K N).mul (iota K N (A i l)) (iota K N (B l j))) (rng n)
  rw [LibDetHom.sum_map K (tpR K N) (iota K N) (iota_add K N) (iota_zero K N)]
  apply sum_ext (toSemi (tpR K N)); intro l
  exact iota_mul K N _ _

/-- **Similarity invariance: PQ = I ⇒ c_k(PMQ) = c_k(M).** -/
theorem c_sim (n k : Nat) (P Q M : LibMat.Mat R)
    (hPQ : ∀ i j, i < n → j < n → LibMat.mmul (toSemi K) n P Q i j = idM K i j) :
    LibCharPolyC.c K k n (LibMat.mmul (toSemi K) n (LibMat.mmul (toSemi K) n P M) Q) = LibCharPolyC.c K k n M := by
  cases Nat.lt_or_ge k (n + 1) with
  | inr hk => exact (LibCoefMult.c_vanish K n _ k hk).trans (LibCoefMult.c_vanish K n M k hk).symm
  | inl hk =>
    let T := tpR K k
    let P' : Nat → Nat → TP R k := fun a b => iota K k (P a b)
    let Q' : Nat → Nat → TP R k := fun a b => iota K k (Q a b)
    let M' : Nat → Nat → TP R k := fun a b => iota K k (M a b)
    have hPQ' : ∀ i j, i < n → j < n → LibMat.mmul (toSemi T) n P' Q' i j = idM T i j := fun i j hi hj => by
      rw [← mmul_map K k n P Q i j, hPQ i j hi hj]
      exact LibDetHom.idM_map K T (iota K k) (iota_add K k) (iota_mul K k) (iota_neg K k) (iota_zero K k) (iota_one K k) i j
    have hs := LibSimInv.det_sim T n P' M' Q' (X K k) hPQ'
    have hm : ∀ i j, i < n → j < n →
        LibEulerSum.imx T (fun a b => iota K k (LibMat.mmul (toSemi K) n (LibMat.mmul (toSemi K) n P M) Q a b)) (X K k) i j
          = LibEulerSum.imx T (LibMat.mmul (toSemi T) n (LibMat.mmul (toSemi T) n P' M') Q') (X K k) i j := fun i j _ _ => by
      show T.add (idM T i j) (T.neg (T.mul (X K k) (iota K k (LibMat.mmul (toSemi K) n (LibMat.mmul (toSemi K) n P M) Q i j))))
        = T.add (idM T i j) (T.neg (T.mul (X K k) (LibMat.mmul (toSemi T) n (LibMat.mmul (toSemi T) n P' M') Q' i j)))
      rw [mmul_map K k n (LibMat.mmul (toSemi K) n P M) Q i j]
      have e : LibMat.mmul (toSemi T) n (fun a b => iota K k (LibMat.mmul (toSemi K) n P M a b)) Q' i j
          = LibMat.mmul (toSemi T) n (LibMat.mmul (toSemi T) n P' M') Q' i j := by
        show sum (toSemi T) (fun l => T.mul (iota K k (LibMat.mmul (toSemi K) n P M i l)) (Q' l j)) (rng n)
          = sum (toSemi T) (fun l => T.mul (LibMat.mmul (toSemi T) n P' M' i l) (Q' l j)) (rng n)
        apply sum_ext (toSemi T); intro l
        rw [mmul_map K k n P M i l]
      rw [e]
    have hd := (det_ext T n _ _ hm).trans hs
    have e := congrArg (fun A => coeff K k A k) hd
    have e1 := coeff_char K k n k (Nat.le_refl k) hk (LibMat.mmul (toSemi K) n (LibMat.mmul (toSemi K) n P M) Q)
    have e2 := coeff_char K k n k (Nat.le_refl k) hk M
    have h := e1.symm.trans (e.trans e2)
    have hsq : K.mul (sg K k) (sg K k) = K.one := LibPrincMinor.sg_sq K k
    calc LibCharPolyC.c K k n (LibMat.mmul (toSemi K) n (LibMat.mmul (toSemi K) n P M) Q)
        = K.mul (K.mul (sg K k) (sg K k)) (LibCharPolyC.c K k n (LibMat.mmul (toSemi K) n (LibMat.mmul (toSemi K) n P M) Q)) := by
          rw [hsq]; exact (K.one_mul _).symm
      _ = K.mul (sg K k) (K.mul (sg K k) (LibCharPolyC.c K k n (LibMat.mmul (toSemi K) n (LibMat.mmul (toSemi K) n P M) Q))) := K.mul_assoc _ _ _
      _ = K.mul (sg K k) (K.mul (sg K k) (LibCharPolyC.c K k n M)) := by rw [h]
      _ = K.mul (K.mul (sg K k) (sg K k)) (LibCharPolyC.c K k n M) := (K.mul_assoc _ _ _).symm
      _ = LibCharPolyC.c K k n M := by rw [hsq]; exact K.one_mul _

end LibCharSim

#print axioms LibCharSim.c_sim

#print axioms LibCharSim.mmul_map
