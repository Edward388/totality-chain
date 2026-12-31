/-
  lib/TPHecke.lean — T46 shared library, cycle 764 (G676): inverse of a 2×2 local factor = characters (Hecke relation a(p^k) = χ_k).

    coeff_char_all   k ≤ N ⇒ [X^k] det(I − X·ιM) = (−1)^k c_k(M)   (also for k > n; c_k = 0)
    cv_s2chi         (1, −c₁, c₂, 0, …) ∗ χ(c₁, c₂) = δ₀       (χ_{k+2} = c₁χ_{k+1} − c₂χ_k)
    hecke2           any 2×2 A, any commutative ring: det(I − X·ιA)⁻¹ = Σ χ_k(c₁(A), c₂(A)) X^k   (in TP N)
    coeff_hecke2     [X^k] det(I − X·ιA)⁻¹ = χ_k(tr A, det A)
  Lean 4 core only, no axioms.
-/
import lib.TPGeom
import lib.SU2Char
import lib.CoefMinorsCor

namespace LibTPHecke
open DetChain LibRing LibNewton LibCvAlg LibTPoly LibTPChar LibTPInv

variable {R : Type} (K : CRing R)

/-- **Coefficients of det(I − X·ιM) for all k ≤ N.** -/
theorem coeff_char_all (N n k : Nat) (hk : k ≤ N) (M : Nat → Nat → R) :
    coeff K N (LibDet.det (tpR K N) n (LibEulerSum.imx (tpR K N) (fun i j => iota K N (M i j)) (X K N))) k
      = K.mul (LibDet.sg K k) (LibCharPolyC.c K k n M) := by
  cases Nat.lt_or_ge k (n + 1) with
  | inl hkn => exact coeff_char K N n k hk hkn M
  | inr hkn =>
    rw [LibCoefMult.c_vanish K n M k hkn]
    rw [LibCharPolyC.char_std, coeff_sum K N _ k hk]
    refine Eq.trans (LibSum.sum_ext_mem (LibSum.toSemi K) _ (fun _ => K.zero) _ (fun j hj => ?_)) ?_
    · have hjk : k ≠ j := fun e => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (LibBinom.mem_rng hj) (e ▸ hkn))
      have e : (tpR K N).mul ((tpR K N).mul (iota K N (LibDet.sg K j)) (pw (tpR K N) (X K N) j))
            (LibCharPolyC.c (tpR K N) j n (fun i j => iota K N (M i j)))
          = (tpR K N).mul (iota K N (K.mul (LibDet.sg K j) (LibCharPolyC.c K j n M))) (pw (tpR K N) (X K N) j) := by
        rw [← LibDetHom.c_map K (tpR K N) (iota K N) (iota_add K N) (iota_mul K N) (iota_neg K N) (iota_zero K N) (iota_one K N) j n M,
          iota_mul]
        generalize iota K N (LibDet.sg K j) = a; generalize iota K N (LibCharPolyC.c K j n M) = b; generalize pw (tpR K N) (X K N) j = x
        generalize tpR K N = T; lib_ring
      show coeff K N ((tpR K N).mul ((tpR K N).mul (LibDet.sg (tpR K N) j) (pw (tpR K N) (X K N) j)) _) k = K.zero
      have hs : LibDet.sg (tpR K N) j = iota K N (LibDet.sg K j) :=
        (LibDetHom.sg_map K (tpR K N) (iota K N) (iota_mul K N) (iota_neg K N) (iota_one K N) j).symm
      rw [hs, e, coeff_iota_mul K N _ _ k hk, coeff_X_pow K N j k hk]
      show K.mul _ (LibLegSum.indK _ (decide (k = j))) = K.zero
      rw [decide_eq_false hjk]; show K.mul _ K.zero = K.zero
      generalize K.mul (LibDet.sg K j) (LibCharPolyC.c K j n M) = v; lib_ring
    · exact (LibSum.sum_zero (LibSum.toSemi K) _).trans (by show K.zero = K.mul (LibDet.sg K k) K.zero; generalize LibDet.sg K k = s; lib_ring)

/-- (1, −c₁, c₂, 0, …) ∗ χ = δ₀. -/
theorem cv_s2chi (s : Nat → R) (c1 c2 : R) (h0 : s 0 = K.one) (h1 : s 1 = K.neg c1) (h2 : s 2 = c2)
    (h3 : ∀ j, s (j + 3) = K.zero) : ∀ k, cv K s (LibSU2Char.chi K c1 c2) k = dl K K.one k
  | 0 => by show K.mul (s 0) K.one = K.one; rw [h0]; lib_ring
  | 1 => by
    show K.add (K.mul (s 0) (LibSU2Char.chi K c1 c2 1)) (K.mul (s 1) (LibSU2Char.chi K c1 c2 0)) = K.zero
    rw [h0, h1]; show K.add (K.mul K.one (K.add (K.mul c1 K.one) (K.neg (K.mul c2 K.zero)))) (K.mul (K.neg c1) K.one) = K.zero; lib_ring
  | k + 2 => by
    show K.add (K.mul (s 0) (LibSU2Char.chi K c1 c2 (k + 2)))
      (K.add (K.mul (s 1) (LibSU2Char.chi K c1 c2 (k + 1))) (cv K (fun i => s (i + 2)) (LibSU2Char.chi K c1 c2) k)) = K.zero
    rw [cv_ext K k (fun i => s (i + 2)) (dl K c2) _ _ (fun i => by
      cases i with
      | zero => exact h2
      | succ i => exact h3 i) (fun _ => rfl), cv_comm, cv_dl_r, h0, h1, LibSU2Char.chi_rec]
    generalize LibSU2Char.chi K c1 c2 (k + 1) = a; generalize LibSU2Char.chi K c1 c2 k = b; lib_ring

/-- **Inverse of a 2×2 local factor = Σ χ_k X^k.** -/
theorem hecke2 (N : Nat) (A : Nat → Nat → R) :
    tinv K N (LibDet.det (tpR K N) 2 (LibEulerSum.imx (tpR K N) (fun i j => iota K N (A i j)) (X K N)))
      = build N (LibSU2Char.chi K (LibCharPolyC.c K 1 2 A) (LibCharPolyC.c K 2 2 A)) := by
  let D := LibDet.det (tpR K N) 2 (LibEulerSum.imx (tpR K N) (fun i j => iota K N (A i j)) (X K N))
  have hc : ∀ k, k ≤ N → coeff K N D k = K.mul (LibDet.sg K k) (LibCharPolyC.c K k 2 A) := fun k hk => coeff_char_all K N 2 k hk A
  have h0 : coeff K N D 0 = K.one := by
    rw [hc 0 (Nat.zero_le N), LibCharPolyC.c0]; show K.mul K.one K.one = K.one; lib_ring
  refine inv_unique (tpR K N) D _ _ (mul_tinv K N D h0) (build_ext N _ _ (fun k hk => ?_))
  show cv K (coeff K N D) (coeff K N (build N (LibSU2Char.chi K _ _))) k = dl K K.one k
  rw [cv_build_r K N _ _ k hk, LibTraceDet.cv_congr_le K k _ (fun j => K.mul (LibDet.sg K j) (LibCharPolyC.c K j 2 A)) _ _
    (fun i hi => hc i (Nat.le_trans hi hk)) (fun _ _ => rfl)]
  refine cv_s2chi K _ _ _ ?_ ?_ ?_ ?_ k
  · show K.mul K.one (LibCharPolyC.c K 0 2 A) = K.one; rw [LibCharPolyC.c0]; lib_ring
  · show K.mul (K.mul K.one (K.neg K.one)) (LibCharPolyC.c K 1 2 A) = K.neg (LibCharPolyC.c K 1 2 A)
    generalize LibCharPolyC.c K 1 2 A = a; lib_ring
  · show K.mul (K.mul (K.mul K.one (K.neg K.one)) (K.neg K.one)) (LibCharPolyC.c K 2 2 A) = LibCharPolyC.c K 2 2 A
    generalize LibCharPolyC.c K 2 2 A = a; lib_ring
  · intro j
    rw [LibCoefMult.c_vanish K 2 A (j + 3) (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le j))))]
    generalize LibDet.sg K (j + 3) = a; lib_ring

/-- **Hecke relation: [X^k] det(I − X·ιA)⁻¹ = χ_k(tr A, det A).** -/
theorem coeff_hecke2 (N k : Nat) (hk : k ≤ N) (A : Nat → Nat → R) :
    coeff K N (tinv K N (LibDet.det (tpR K N) 2 (LibEulerSum.imx (tpR K N) (fun i j => iota K N (A i j)) (X K N)))) k
      = LibSU2Char.chi K (LibMat.trace (LibSum.toSemi K) 2 A) (LibDet.det K 2 A) k := by
  rw [hecke2, coeff_build K N _ k hk, LibCharPolyC.c1, LibCoefMinorsCor.c_top]

end LibTPHecke

#print axioms LibTPHecke.coeff_char_all
#print axioms LibTPHecke.hecke2
#print axioms LibTPHecke.coeff_hecke2

#print axioms LibTPHecke.cv_s2chi
