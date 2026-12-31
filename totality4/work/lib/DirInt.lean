/-
  lib/DirInt.lean — T46 shared library, cycle 819 (G779): integrality of Dirichlet coefficients.

    IsZ x          ∃ p q, x = castN p − castN q   (image of an integer)
    isZ_add/mul/neg/one/zero/sg
    cv_isZ         F i, G i integers for all i ≤ k ⇒ (F ∗ G)_k integer
    dir_isZ        all c_j(M) integers ⇒ all a_k = [X^k] det(I − X·ιM)⁻¹ (k ≤ N) integers
  Lean 4 core only, no axioms.
-/
import lib.RecConv

namespace LibDirInt
open DetChain LibRing LibNewton LibCvAlg LibTPoly LibTPInv LibTPDirichlet

variable {R : Type} (K : CRing R)

def IsZ (x : R) : Prop := ∃ p q : Nat, x = K.add (castN K p) (K.neg (castN K q))

theorem isZ_zero : IsZ K K.zero := ⟨0, 0, by show K.zero = K.add K.zero (K.neg K.zero); lib_ring⟩
theorem isZ_one : IsZ K K.one := ⟨1, 0, by show K.one = K.add (K.add K.one K.zero) (K.neg K.zero); lib_ring⟩

theorem isZ_add {x y : R} (hx : IsZ K x) (hy : IsZ K y) : IsZ K (K.add x y) := by
  obtain ⟨p, q, rfl⟩ := hx; obtain ⟨r, s, rfl⟩ := hy
  refine ⟨p + r, q + s, ?_⟩
  rw [LibRingZ.castN_add', LibRingZ.castN_add']
  generalize castN K p = a; generalize castN K q = b; generalize castN K r = c; generalize castN K s = d; lib_ring

theorem isZ_neg {x : R} (hx : IsZ K x) : IsZ K (K.neg x) := by
  obtain ⟨p, q, rfl⟩ := hx
  refine ⟨q, p, ?_⟩
  generalize castN K p = a; generalize castN K q = b; lib_ring

theorem isZ_mul {x y : R} (hx : IsZ K x) (hy : IsZ K y) : IsZ K (K.mul x y) := by
  obtain ⟨p, q, rfl⟩ := hx; obtain ⟨r, s, rfl⟩ := hy
  refine ⟨p * r + q * s, p * s + q * r, ?_⟩
  rw [LibRingZ.castN_add', LibRingZ.castN_add', LibRingZ.castN_mul', LibRingZ.castN_mul', LibRingZ.castN_mul', LibRingZ.castN_mul']
  generalize castN K p = a; generalize castN K q = b; generalize castN K r = c; generalize castN K s = d; lib_ring

theorem isZ_sg : ∀ j, IsZ K (LibDet.sg K j)
  | 0 => isZ_one K
  | j + 1 => isZ_mul K (isZ_sg j) (isZ_neg K (isZ_one K))

theorem cv_isZ : ∀ (k : Nat) (F G : Nat → R), (∀ i, i ≤ k → IsZ K (F i)) → (∀ i, i ≤ k → IsZ K (G i)) → IsZ K (cv K F G k)
  | 0, F, G, hF, hG => isZ_mul K (hF 0 (Nat.le_refl 0)) (hG 0 (Nat.le_refl 0))
  | k + 1, F, G, hF, hG =>
    isZ_add K (isZ_mul K (hF 0 (Nat.zero_le _)) (hG (k + 1) (Nat.le_refl _)))
      (cv_isZ k (fun i => F (i + 1)) G (fun i hi => hF (i + 1) (Nat.succ_le_succ hi)) (fun i hi => hG i (Nat.le_succ_of_le hi)))

/-- **Integer characteristic polynomial ⇒ integer Dirichlet coefficients.** -/
theorem dir_isZ (N n : Nat) (M : Nat → Nat → R) (hc : ∀ j, IsZ K (LibCharPolyC.c K j n M)) :
    ∀ F k, k ≤ F → k ≤ N → IsZ K (coeff K N (tinv K N (Dm K N n M)) k)
  | 0, k, hk, _ => by
    rw [Nat.le_antisymm hk (Nat.zero_le k)]
    have := hecke_rec K N n 0 (Nat.zero_le N) M
    have e : cv K (fun j => K.mul (LibDet.sg K j) (LibCharPolyC.c K j n M)) (coeff K N (tinv K N (Dm K N n M))) 0
        = K.mul (K.mul K.one (LibCharPolyC.c K 0 n M)) (coeff K N (tinv K N (Dm K N n M)) 0) := rfl
    rw [e, LibCharPolyC.c0] at this
    have this' : K.mul (K.mul K.one K.one) (coeff K N (tinv K N (Dm K N n M)) 0) = K.one := this
    have e2 : coeff K N (tinv K N (Dm K N n M)) 0 = K.one := by lib_lc K [this'] [K.one]
    rw [e2]; exact isZ_one K
  | F + 1, k, hk, hkN => by
    cases k with
    | zero => exact dir_isZ N n M hc F 0 (Nat.zero_le F) hkN
    | succ k =>
      have h := hecke_rec K N n (k + 1) hkN M
      generalize hA : coeff K N (tinv K N (Dm K N n M)) = a at h ⊢
      have e : cv K (fun j => K.mul (LibDet.sg K j) (LibCharPolyC.c K j n M)) a (k + 1)
          = K.add (K.mul (K.mul K.one (LibCharPolyC.c K 0 n M)) (a (k + 1)))
              (cv K (fun j => K.mul (LibDet.sg K (j + 1)) (LibCharPolyC.c K (j + 1) n M)) a k) := rfl
      rw [e, LibCharPolyC.c0] at h
      have h' : K.add (K.mul (K.mul K.one K.one) (a (k + 1)))
          (cv K (fun j => K.mul (LibDet.sg K (j + 1)) (LibCharPolyC.c K (j + 1) n M)) a k) = K.zero := h
      have ea : a (k + 1) = K.neg (cv K (fun j => K.mul (LibDet.sg K (j + 1)) (LibCharPolyC.c K (j + 1) n M)) a k) := by
        lib_lc K [h'] [K.one]
      rw [ea]
      refine isZ_neg K (cv_isZ K k _ _ (fun i _ => isZ_mul K (isZ_sg K _) (hc _)) (fun i hi => ?_))
      rw [← hA]
      exact dir_isZ N n M hc F i (Nat.le_trans hi (Nat.le_of_succ_le_succ hk)) (Nat.le_trans (Nat.le_succ_of_le hi) hkN)

end LibDirInt

#print axioms LibDirInt.dir_isZ

#print axioms LibDirInt.isZ_zero
#print axioms LibDirInt.isZ_one
#print axioms LibDirInt.isZ_add
#print axioms LibDirInt.isZ_neg
#print axioms LibDirInt.isZ_mul
#print axioms LibDirInt.isZ_sg
#print axioms LibDirInt.cv_isZ
