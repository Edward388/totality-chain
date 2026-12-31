/-
  lib/CharCGSim.lean — T46 shared library, cycle 743 (G638, G639): similarity invariance of the coefficients of A ⊗ Sym²A and of block sums.

    c_cg_sim   PQ = I ⇒ c_k(fl(PAQ ⊗ Sym²(PAQ))) = c_k(fl(A ⊗ Sym²A))   (any k)
    iota_dsum  ι (A ⊕ B)_{ij} = (ιA ⊕ ιB)_{ij}
    c_dsum_sim PQ = I, P'Q' = I ⇒ c_k(PAQ ⊕ P'BQ') = c_k(A ⊕ B)
  Lean 4 core only, no axioms.
-/
import lib.CharKronId
import lib.KronConj

namespace LibCharCGSim
open DetChain LibRing LibSum LibDet LibTPoly LibTPChar LibKron LibKronDetGen LibSym2

variable {R : Type} (K : CRing R)

/-- **Similarity invariance of the Clebsch–Gordan coefficients.** -/
theorem c_cg_sim (k : Nat) (P Q A : LibMat.Mat R)
    (hPQ : ∀ i j, i < 2 → j < 2 → LibMat.mmul (toSemi K) 2 P Q i j = idM K i j) :
    LibCharPolyC.c K k (3 * 2) (fl 3 (kron K (LibMat.mmul (toSemi K) 2 (LibMat.mmul (toSemi K) 2 P A) Q)
        (s2 K (LibMat.mmul (toSemi K) 2 (LibMat.mmul (toSemi K) 2 P A) Q))))
      = LibCharPolyC.c K k (3 * 2) (fl 3 (kron K A (s2 K A))) := by
  cases Nat.lt_or_ge k (3 * 2 + 1) with
  | inr hk => exact (LibCoefMult.c_vanish K _ _ k hk).trans (LibCoefMult.c_vanish K _ _ k hk).symm
  | inl hk =>
    apply LibCharTransfer.c_transfer K _ k hk
    have hPQT : ∀ i j, i < 2 → j < 2 → LibMat.mmul (toSemi (tpR K k)) 2 (fun a b => iota K k (P a b)) (fun a b => iota K k (Q a b)) i j = idM (tpR K k) i j :=
      fun i j hi hj => by
        rw [← LibCharSim.mmul_map K k 2 P Q i j, hPQ i j hi hj]
        exact LibDetHom.idM_map K (tpR K k) (iota K k) (iota_add K k) (iota_mul K k) (iota_neg K k) (iota_zero K k) (iota_one K k) i j
    have hs := LibKronConj.cg_conj_det (tpR K k) (fun a b => iota K k (P a b)) (fun a b => iota K k (Q a b)) (fun a b => iota K k (A a b)) hPQT (X K k)
    have h3 := fun a b => LibCharKron.mmul3_map K k 2 P A Q a b
    refine Eq.trans (det_ext (tpR K k) _ _ _ (fun p q _ _ => ?_)) (hs.trans (det_ext (tpR K k) _ _ _ (fun p q _ _ => ?_)))
    · refine congrArg (fun z => (tpR K k).add (idM (tpR K k) p q) ((tpR K k).neg ((tpR K k).mul (X K k) z))) ?_
      refine (iota_mul K k _ _).trans (congr (congrArg (tpR K k).mul (h3 _ _)) ?_)
      exact (LibCharSymConj.iota_s2 K k _ _ _).trans (LibCharSymConj.s2_congr (tpR K k) _ _ h3 _ _)
    · refine congrArg (fun z => (tpR K k).add (idM (tpR K k) p q) ((tpR K k).neg ((tpR K k).mul (X K k) z))) ?_
      refine Eq.symm ((iota_mul K k _ _).trans (congrArg ((tpR K k).mul _) ?_))
      exact LibCharSymConj.iota_s2 K k A _ _

theorem iota_dsum (k n : Nat) (A B : Nat → Nat → R) (i j : Nat) :
    iota K k (LibEulerSum.dsum K A B n i j) = LibEulerSum.dsum (tpR K k) (fun a b => iota K k (A a b)) (fun a b => iota K k (B a b)) n i j := by
  unfold LibEulerSum.dsum; dsimp only
  generalize Nat.blt i n = b1; generalize Nat.blt j n = b2
  cases b1 <;> cases b2 <;> dsimp only [cond] <;> first | rfl | exact iota_zero K k

theorem dsum_congr {S : Type} (L : CRing S) (n : Nat) (A A' B B' : Nat → Nat → S) (hA : ∀ a b, A a b = A' a b) (hB : ∀ a b, B a b = B' a b)
    (i j : Nat) : LibEulerSum.dsum L A B n i j = LibEulerSum.dsum L A' B' n i j := by
  unfold LibEulerSum.dsum
  rw [hA i j, hB (i - n) (j - n)]

/-- **Similarity invariance of the block-sum coefficients.** -/
theorem c_dsum_sim (n m k : Nat) (A P Q B P' Q' : LibMat.Mat R)
    (hPQ : ∀ i j, i < n → j < n → LibMat.mmul (toSemi K) n P Q i j = idM K i j)
    (hPQ' : ∀ i j, i < m → j < m → LibMat.mmul (toSemi K) m P' Q' i j = idM K i j) :
    LibCharPolyC.c K k (n + m) (LibEulerSum.dsum K (LibMat.mmul (toSemi K) n (LibMat.mmul (toSemi K) n P A) Q)
        (LibMat.mmul (toSemi K) m (LibMat.mmul (toSemi K) m P' B) Q') n)
      = LibCharPolyC.c K k (n + m) (LibEulerSum.dsum K A B n) := by
  cases Nat.lt_or_ge k (n + m + 1) with
  | inr hk => exact (LibCoefMult.c_vanish K _ _ k hk).trans (LibCoefMult.c_vanish K _ _ k hk).symm
  | inl hk =>
    apply LibCharTransfer.c_transfer K _ k hk
    have hT : ∀ (N : Nat) (P Q : LibMat.Mat R), (∀ i j, i < N → j < N → LibMat.mmul (toSemi K) N P Q i j = idM K i j) →
        ∀ i j, i < N → j < N → LibMat.mmul (toSemi (tpR K k)) N (fun a b => iota K k (P a b)) (fun a b => iota K k (Q a b)) i j = idM (tpR K k) i j :=
      fun N P Q h i j hi hj => by
        rw [← LibCharSim.mmul_map K k N P Q i j, h i j hi hj]
        exact LibDetHom.idM_map K (tpR K k) (iota K k) (iota_add K k) (iota_mul K k) (iota_neg K k) (iota_zero K k) (iota_one K k) i j
    have hs := LibDsumSim.dsum_sim (tpR K k) n m (fun a b => iota K k (A a b)) (fun a b => iota K k (P a b)) (fun a b => iota K k (Q a b))
      (fun a b => iota K k (B a b)) (fun a b => iota K k (P' a b)) (fun a b => iota K k (Q' a b)) (hT n P Q hPQ) (hT m P' Q' hPQ') (X K k)
    refine Eq.trans (det_ext (tpR K k) _ _ _ (fun p q _ _ => ?_)) (hs.trans (det_ext (tpR K k) _ _ _ (fun p q _ _ => ?_)))
    · refine congrArg (fun z => (tpR K k).add (idM (tpR K k) p q) ((tpR K k).neg ((tpR K k).mul (X K k) z))) ?_
      exact (iota_dsum K k n _ _ p q).trans (dsum_congr (tpR K k) n _ _ _ _
        (fun a b => LibCharKron.mmul3_map K k n P A Q a b) (fun a b => LibCharKron.mmul3_map K k m P' B Q' a b) p q)
    · exact congrArg (fun z => (tpR K k).add (idM (tpR K k) p q) ((tpR K k).neg ((tpR K k).mul (X K k) z))) (iota_dsum K k n A B p q).symm

end LibCharCGSim

#print axioms LibCharCGSim.c_cg_sim
#print axioms LibCharCGSim.c_dsum_sim

#print axioms LibCharCGSim.iota_dsum
#print axioms LibCharCGSim.dsum_congr
