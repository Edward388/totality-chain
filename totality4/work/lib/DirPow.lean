/-
  lib/DirPow.lean — T46 shared library, cycle 777 (G700, G701): global a_{A⊗I_m} = a_A^{⋆m}, μ_{A⊕B} = μ_A ⋆ μ_B.

    dpow f m        f^{⋆m} (f^{⋆0} = δ)
    dpow_mult       f multiplicative ⇒ f^{⋆m} multiplicative
    dpow_local      at p^k, f^{⋆m}(p^k) = [X^k] (D_A⁻¹)^m
    kron_id_euler   a_{A⊗I_m} = a_A^{⋆m}           (all n > 0)
    Dm_dsum         det(I − X·ι(A ⊕ B)) = D_A·D_B
    mu_dsum         μ_{A⊕B} = μ_A ⋆ μ_B             (all n > 0)
  Lean 4 core only, no axioms.
-/
import lib.DirTwist

namespace LibDirPow
open DetChain LibRing LibNewton LibCvAlg LibTPoly LibTPChar LibTPInv LibTPDirichlet LibPrimePow

variable {R : Type} (K : CRing R)

def dpow (f : Nat → R) : Nat → Nat → R
  | 0 => LibDirInverse.ed K
  | m + 1 => LibDirConv.dconv K f (dpow f m)

theorem dpow_mult (f : Nat → R) (hf : LibDirConv.Mult K f) : ∀ m, LibDirConv.Mult K (dpow K f m)
  | 0 => LibDirInverse.ed_mult K
  | m + 1 => fun a b ha hb hc => LibDirConv.dconv_mult K f (dpow K f m) hf (dpow_mult f hf m) a b ha hb hc

theorem dpow_local {p : Nat} (hp : Prime p) (n : Nat) (A : Nat → Nat → R) (f : Nat → R)
    (hfl : ∀ j N, j ≤ N → f (p ^ j) = coeff K N (tinv K N (Dm K N n A)) j) :
    ∀ m k N, k ≤ N → dpow K f m (p ^ k) = coeff K N (pw (tpR K N) (tinv K N (Dm K N n A)) m) k
  | 0, k, N, hk => by
    show LibDirInverse.ed K (p ^ k) = coeff K N (build N (dl K K.one)) k
    rw [LibDirInverse.ed_pow K hp k, coeff_build K N _ k hk]
  | m + 1, k, N, hk => by
    show LibDirConv.dconv K f (dpow K f m) (p ^ k) = coeff K N ((tpR K N).mul (pw (tpR K N) _ m) _) k
    rw [(tpR K N).mul_comm, coeff_mul K N _ _ k hk, LibDirConvPow.dconv_pow K hp]
    exact LibTraceDet.cv_congr_le K k _ _ _ _ (fun i hi => hfl i N (Nat.le_trans hi hk))
      (fun j hj => dpow_local hp n A f hfl m j N (Nat.le_trans hj hk))

/-- **Global: a_{A⊗I_m} = a_A^{⋆m}.** -/
theorem kron_id_euler (n' m' : Nat) (Ap : Nat → Nat → Nat → R) (f g : Nat → R)
    (hf : LibDirConv.Mult K f) (hg : LibDirConv.Mult K g)
    (hfl : ∀ p j N, Prime p → j ≤ N → f (p ^ j) = coeff K N (tinv K N (Dm K N (n' + 1) (Ap p))) j)
    (hgl : ∀ p k, Prime p → g (p ^ k) = coeff K k (tinv K k (Dm K k ((m' + 1) * (n' + 1))
        (LibKronDetGen.fl (m' + 1) (LibKron.kron K (Ap p) (LibDet.idM K))))) k) :
    ∀ x, 0 < x → g x = dpow K f (m' + 1) x := fun x hx =>
  LibMultUnique.mult_unique K g _ hg (dpow_mult K f hf (m' + 1))
    (fun p k hp => by
      rw [hgl p k hp, inv_kron_id, dpow_local K hp (n' + 1) (Ap p) f (fun j N hj => hfl p j N hp hj) (m' + 1) k k (Nat.le_refl k)])
    x x (Nat.le_refl x) hx

theorem Dm_dsum (N n m : Nat) (A B : Nat → Nat → R) :
    Dm K N (n + m) (LibEulerSum.dsum K A B n) = (tpR K N).mul (Dm K N n A) (Dm K N m B) := by
  refine Eq.trans (LibDet.det_ext (tpR K N) (n + m) _ (LibEulerSum.imx (tpR K N)
    (LibEulerSum.dsum (tpR K N) (fun i j => iota K N (A i j)) (fun i j => iota K N (B i j)) n) (X K N)) (fun i j _ _ => ?_)) ?_
  · exact congrArg (fun z => (tpR K N).add (LibDet.idM (tpR K N) i j) ((tpR K N).neg ((tpR K N).mul (X K N) z)))
      (LibCharCGSim.iota_dsum K N n A B i j)
  · exact LibEulerSum.det_dsum_euler (tpR K N) _ _ n m (X K N)

/-- **Global: μ_{A⊕B} = μ_A ⋆ μ_B.** -/
theorem mu_dsum (n m : Nat) (Ap Bp : Nat → Nat → Nat → R) (μa μb μc : Nat → R)
    (ha : LibDirConv.Mult K μa) (hb : LibDirConv.Mult K μb) (hc : LibDirConv.Mult K μc)
    (hal : ∀ p j, Prime p → μa (p ^ j) = K.mul (LibDet.sg K j) (LibCharPolyC.c K j n (Ap p)))
    (hbl : ∀ p j, Prime p → μb (p ^ j) = K.mul (LibDet.sg K j) (LibCharPolyC.c K j m (Bp p)))
    (hcl : ∀ p j, Prime p → μc (p ^ j) = K.mul (LibDet.sg K j) (LibCharPolyC.c K j (n + m) (LibEulerSum.dsum K (Ap p) (Bp p) n))) :
    ∀ x, 0 < x → μc x = LibDirConv.dconv K μa μb x := fun x hx =>
  LibMultUnique.mult_unique K μc _ hc (LibDirConv.dconv_mult K μa μb ha hb)
    (fun p k hp => by
      rw [hcl p k hp, LibDirConvPow.dconv_pow K hp, ← LibTPHecke.coeff_char_all K k (n + m) k (Nat.le_refl k)]
      refine (congrArg (fun T => coeff K k T k) (Dm_dsum K k n m (Ap p) (Bp p))).trans ?_
      show coeff K k ((tpR K k).mul _ _) k = _
      rw [coeff_mul K k _ _ k (Nat.le_refl k)]
      exact LibTraceDet.cv_congr_le K k _ _ _ _
        (fun i hi => (LibTPHecke.coeff_char_all K k n i hi (Ap p)).trans (hal p i hp).symm)
        (fun j hj => (LibTPHecke.coeff_char_all K k m j hj (Bp p)).trans (hbl p j hp).symm))
    x x (Nat.le_refl x) hx

end LibDirPow

#print axioms LibDirPow.kron_id_euler
#print axioms LibDirPow.mu_dsum

#print axioms LibDirPow.dpow_mult
#print axioms LibDirPow.dpow_local
#print axioms LibDirPow.Dm_dsum
