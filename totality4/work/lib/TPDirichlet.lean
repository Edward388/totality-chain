/-
  lib/TPDirichlet.lean — T46 shared library, cycle 769 (G683–G685): Dirichlet coefficients of GL_n local factors (any n×n, any commutative ring).

    Dm N n M        det(I − X·ιM) ∈ TP N;  D0: constant term 1
    hecke_rec       Σ_{j≤k} (−1)^j c_j(M) a_{k−j} = δ_{k0}   (a_k = [X^k] Dm⁻¹, k ≤ N)
    rec_unique      if b satisfies the same recursion then b_k = a_k (k ≤ N)
    inv_dsum        inverse of (A ⊕ B) = inverse of A · inverse of B;  coeff_inv_dsum: a(A ⊕ B) = a(A) ∗ a(B)
    inv_pow, inv_kron_id   inverse of (A ⊗ I_m) = (inverse of A)^m
  Lean 4 core only, no axioms.
-/
import lib.TPHomogOnes
import lib.KronEuler

namespace LibTPDirichlet
open DetChain LibRing LibNewton LibCvAlg LibTPoly LibTPChar LibTPInv

variable {R : Type} (K : CRing R)

abbrev Dm (N n : Nat) (M : Nat → Nat → R) : TP R N :=
  LibDet.det (tpR K N) n (LibEulerSum.imx (tpR K N) (fun i j => iota K N (M i j)) (X K N))

theorem D0 (N n : Nat) (M : Nat → Nat → R) : coeff K N (Dm K N n M) 0 = K.one := by
  rw [LibTPHecke.coeff_char_all K N n 0 (Nat.zero_le N), LibCharPolyC.c0]; show K.mul K.one K.one = K.one; lib_ring

/-- **GL_n Hecke recursion.** -/
theorem hecke_rec (N n k : Nat) (hk : k ≤ N) (M : Nat → Nat → R) :
    cv K (fun j => K.mul (LibDet.sg K j) (LibCharPolyC.c K j n M)) (coeff K N (tinv K N (Dm K N n M))) k = dl K K.one k := by
  have h : coeff K N ((tpR K N).mul (Dm K N n M) (tinv K N (Dm K N n M))) k = coeff K N (tpR K N).one k :=
    congrArg (fun T => coeff K N T k) (mul_tinv K N _ (D0 K N n M))
  rw [coeff_mul K N _ _ k hk] at h
  refine Eq.trans ?_ (h.trans (coeff_build K N _ k hk))
  exact LibTraceDet.cv_congr_le K k _ _ _ _ (fun i hi => (LibTPHecke.coeff_char_all K N n i (Nat.le_trans hi hk) M).symm) (fun _ _ => rfl)

/-- **Uniqueness of the recursion.** -/
theorem rec_unique (N n : Nat) (M : Nat → Nat → R) (b : Nat → R)
    (hb : ∀ k, k ≤ N → cv K (fun j => K.mul (LibDet.sg K j) (LibCharPolyC.c K j n M)) b k = dl K K.one k)
    (k : Nat) (hk : k ≤ N) : b k = coeff K N (tinv K N (Dm K N n M)) k := by
  have e : build N b = tinv K N (Dm K N n M) := by
    refine inv_unique (tpR K N) (Dm K N n M) _ _ (build_ext N _ _ (fun k hk => ?_)) (mul_tinv K N _ (D0 K N n M))
    show cv K (coeff K N (Dm K N n M)) (coeff K N (build N b)) k = dl K K.one k
    rw [cv_build_r K N _ _ k hk]
    refine Eq.trans (LibTraceDet.cv_congr_le K k _ _ _ _ (fun i hi => LibTPHecke.coeff_char_all K N n i (Nat.le_trans hi hk) M) (fun _ _ => rfl)) ?_
    exact hb k hk
  rw [← e, coeff_build K N _ k hk]

/-- **Inverse of a block sum = product of inverses.** -/
theorem inv_dsum (N n m : Nat) (A B : Nat → Nat → R) :
    tinv K N (Dm K N (n + m) (LibEulerSum.dsum K A B n)) = (tpR K N).mul (tinv K N (Dm K N n A)) (tinv K N (Dm K N m B)) := by
  have hD : Dm K N (n + m) (LibEulerSum.dsum K A B n) = (tpR K N).mul (Dm K N n A) (Dm K N m B) := by
    refine Eq.trans (LibDet.det_ext (tpR K N) (n + m) _ (LibEulerSum.imx (tpR K N)
      (LibEulerSum.dsum (tpR K N) (fun i j => iota K N (A i j)) (fun i j => iota K N (B i j)) n) (X K N)) (fun i j _ _ => ?_)) ?_
    · exact congrArg (fun z => (tpR K N).add (LibDet.idM (tpR K N) i j) ((tpR K N).neg ((tpR K N).mul (X K N) z)))
        (LibCharCGSim.iota_dsum K N n A B i j)
    · exact LibEulerSum.det_dsum_euler (tpR K N) _ _ n m (X K N)
  refine (inv_unique (tpR K N) _ _ _ (mul_tinv K N _ (D0 K N _ _)) ?_)
  rw [hD]
  exact inv_mul (tpR K N) _ _ _ _ (mul_tinv K N _ (D0 K N n A)) (mul_tinv K N _ (D0 K N m B))

/-- **a(A ⊕ B) = a(A) ∗ a(B).** -/
theorem coeff_inv_dsum (N n m k : Nat) (hk : k ≤ N) (A B : Nat → Nat → R) :
    coeff K N (tinv K N (Dm K N (n + m) (LibEulerSum.dsum K A B n))) k
      = cv K (coeff K N (tinv K N (Dm K N n A))) (coeff K N (tinv K N (Dm K N m B))) k := by
  rw [inv_dsum, coeff_mul K N _ _ k hk]

theorem inv_pow {S : Type} (L : CRing S) (u v : S) (h : L.mul u v = L.one) : ∀ e, L.mul (pw L u e) (pw L v e) = L.one
  | 0 => L.one_mul L.one
  | e + 1 => by
    show L.mul (L.mul (pw L u e) u) (L.mul (pw L v e) v) = L.one
    exact inv_mul L _ _ _ _ (inv_pow L u v h e) h

/-- **Inverse of (A ⊗ I_m) = (inverse of A)^m.** -/
theorem inv_kron_id (N n' m' : Nat) (A : Nat → Nat → R) :
    tinv K N (Dm K N ((m' + 1) * (n' + 1)) (LibKronDetGen.fl (m' + 1) (LibKron.kron K A (LibDet.idM K))))
      = pw (tpR K N) (tinv K N (Dm K N (n' + 1) A)) (m' + 1) := by
  have hD : Dm K N ((m' + 1) * (n' + 1)) (LibKronDetGen.fl (m' + 1) (LibKron.kron K A (LibDet.idM K)))
      = pw (tpR K N) (Dm K N (n' + 1) A) (m' + 1) := by
    refine Eq.trans (LibDet.det_ext (tpR K N) _ _ _ (fun p q _ _ => ?_)) (LibKronEuler.euler_AI (tpR K N) (fun i j => iota K N (A i j)) n' m' (X K N))
    show (tpR K N).add (LibDet.idM (tpR K N) p q) ((tpR K N).neg ((tpR K N).mul (X K N) (iota K N (K.mul _ _))))
      = (tpR K N).add (LibDet.idM (tpR K N) p q) ((tpR K N).neg ((tpR K N).mul (X K N) ((tpR K N).mul _ _)))
    rw [iota_mul K N, LibDetHom.idM_map K (tpR K N) (iota K N) (iota_add K N) (iota_mul K N) (iota_neg K N) (iota_zero K N) (iota_one K N)]
  refine (inv_unique (tpR K N) _ _ _ (mul_tinv K N _ (D0 K N _ _)) ?_)
  rw [hD]
  exact inv_pow (tpR K N) _ _ (mul_tinv K N _ (D0 K N _ A)) (m' + 1)

end LibTPDirichlet

#print axioms LibTPDirichlet.hecke_rec
#print axioms LibTPDirichlet.rec_unique
#print axioms LibTPDirichlet.coeff_inv_dsum
#print axioms LibTPDirichlet.inv_kron_id

#print axioms LibTPDirichlet.D0
#print axioms LibTPDirichlet.inv_dsum
#print axioms LibTPDirichlet.inv_pow
