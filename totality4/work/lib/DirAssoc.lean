/-
  lib/DirAssoc.lean — T46 shared library, cycle 826 (G796–G799): associativity and unit of Dirichlet convolution of multiplicative functions, σ_k ⋆ μ = id^k.

    dconv_assoc   f, g, h multiplicative ⇒ (f ⋆ g) ⋆ h = f ⋆ (g ⋆ h)   (all n > 0)
    dconv_unit    f multiplicative ⇒ f ⋆ δ = f
    sig_mobius    σ_k ⋆ μ = id^k
    sig_p         σ_k(p) = 1 + p^k
  (two multiplicative functions agreeing at prime powers are equal — MultUnique; at prime powers CvAlg.cv_assoc, cv_dl_r.)
  Lean 4 core only, no axioms.
-/
import lib.DivFun

namespace LibDirAssoc
open DetChain LibRing LibSum LibNewton LibCvAlg LibPrimePow LibDirConv

variable {R : Type} (K : CRing R)

/-- **Associativity (multiplicative).** -/
theorem dconv_assoc (f g h : Nat → R) (hf : Mult K f) (hg : Mult K g) (hh : Mult K h) :
    ∀ x, 0 < x → dconv K (dconv K f g) h x = dconv K f (dconv K g h) x := fun x hx =>
  LibMultUnique.mult_unique K _ _ (dconv_mult K _ h (dconv_mult K f g hf hg) hh) (dconv_mult K f _ hf (dconv_mult K g h hg hh))
    (fun p k hp => by
      rw [LibDirConvPow.dconv_pow K hp, LibDirConvPow.dconv_pow K hp]
      rw [cv_ext K k (fun j => dconv K f g (p ^ j)) (fun j => cv K (fun i => f (p ^ i)) (fun i => g (p ^ i)) j) _ _
          (fun j => LibDirConvPow.dconv_pow K hp f g j) (fun _ => rfl),
        cv_ext K k (fun j => f (p ^ j)) (fun j => f (p ^ j)) (fun j => dconv K g h (p ^ j)) (fun j => cv K (fun i => g (p ^ i)) (fun i => h (p ^ i)) j)
          (fun _ => rfl) (fun j => LibDirConvPow.dconv_pow K hp g h j)]
      exact cv_assoc K k _ _ _)
    x x (Nat.le_refl x) hx

/-- **Unit: f ⋆ δ = f.** -/
theorem dconv_unit (f : Nat → R) (hf : Mult K f) (h1 : f 1 = K.one) :
    ∀ x, 0 < x → dconv K f (LibDirInverse.ed K) x = f x := fun x hx =>
  LibMultUnique.mult_unique K _ f (dconv_mult K f _ hf (LibDirInverse.ed_mult K)) hf
    (fun p k hp => by
      rw [LibDirConvPow.dconv_pow K hp, cv_ext K k _ (fun j => f (p ^ j)) _ (dl K K.one) (fun _ => rfl)
        (fun j => LibDirInverse.ed_pow K hp j), cv_dl_r]
      generalize f (p ^ k) = v; lib_ring)
    x x (Nat.le_refl x) hx

theorem one_mobius : ∀ y, 0 < y → dconv K (LibDivFun.one1 K) (LibMobius.mu K) y = LibDirInverse.ed K y :=
  LibDirMobius.zeta_mobius K (LibDivFun.one1 K) (LibDivFun.one1_mult K) (fun _ j N _ hj => by
    show K.one = _
    rw [LibDirGL2.Dm1, LibTPGeom.coeff_tinv_fac K N K.one j hj, LibTPHomogOnes.pw_one])

/-- **σ_k ⋆ μ = id^k.** -/
theorem sig_mobius (k : Nat) : ∀ x, 0 < x → dconv K (LibDivFun.sig K k) (LibMobius.mu K) x = LibDivFun.idk K k x := by
  intro x hx
  show dconv K (dconv K (LibDivFun.idk K k) (LibDivFun.one1 K)) (LibMobius.mu K) x = _
  rw [dconv_assoc K _ _ _ (LibDivFun.idk_mult K k) (LibDivFun.one1_mult K) (LibDirMobius.mu_mult K) x hx]
  have e : dconv K (LibDivFun.idk K k) (dconv K (LibDivFun.one1 K) (LibMobius.mu K)) x
      = dconv K (LibDivFun.idk K k) (LibDirInverse.ed K) x := by
    unfold dconv
    apply sum_ext_mem (toSemi K); intro d hd
    have ⟨h1, hdv⟩ := LibDivs.mem_divs hd
    show K.mul _ (dconv K (LibDivFun.one1 K) (LibMobius.mu K) (LibDivSum.cof x d)) = K.mul _ (LibDirInverse.ed K (LibDivSum.cof x d))
    rw [one_mobius K _ (LibDivSum.cof_pos hx h1 hdv)]
  rw [e]
  exact dconv_unit K _ (LibDivFun.idk_mult K k) (by
    show pw K (K.add K.one K.zero) k = K.one
    rw [show K.add K.one K.zero = K.one from by lib_ring, LibTPHomogOnes.pw_one]) x hx

theorem sig_p {p : Nat} (hp : LibPrimePow.Prime p) (k : Nat) :
    LibDivFun.sig K k p = K.add K.one (pw K (castN K p) k) := by
  have := LibDivFun.sig_pp K hp k 1
  rw [LibDirMobius.pow1] at this
  rw [this]
  show K.add (K.mul (pw K (castN K 1) k) K.one) (K.mul (pw K (castN K (1 * p)) k) K.one) = _
  rw [Nat.one_mul, show castN K 1 = K.one from by show K.add K.one K.zero = K.one; lib_ring, LibTPHomogOnes.pw_one]
  generalize pw K (castN K p) k = v; lib_ring

end LibDirAssoc
#print axioms LibDirAssoc.dconv_assoc
#print axioms LibDirAssoc.sig_mobius
#print axioms LibDirAssoc.sig_p

#print axioms LibDirAssoc.dconv_unit
#print axioms LibDirAssoc.one_mobius
