/-
  lib/DirInvert.lean — T46 shared library, cycle 832 (G816–G818): commutativity for multiplicative functions, general Möbius inversion, Jordan φ_k.

    dconv_comm_m   f, g multiplicative ⇒ f ⋆ g = g ⋆ f            (no DecidableEq needed)
    dconv_congr_r  g = g' (on positive integers) ⇒ f ⋆ g = f ⋆ g'
    invert_zeta    f multiplicative, f(1) = 1 ⇒ (f ⋆ 1) ⋆ μ = f
    invert_mu      f multiplicative, f(1) = 1 ⇒ (f ⋆ μ) ⋆ 1 = f
    jordan_gauss   φ_k := id^k ⋆ μ,  φ_k ⋆ 1 = id^k
  Lean 4 core only, no axioms.
-/
import lib.DirAssoc

namespace LibDirInvert
open DetChain LibRing LibSum LibNewton LibCvAlg LibPrimePow LibDirConv

variable {R : Type} (K : CRing R)

theorem dconv_comm_m (f g : Nat → R) (hf : Mult K f) (hg : Mult K g) :
    ∀ x, 0 < x → dconv K f g x = dconv K g f x := fun x hx =>
  LibMultUnique.mult_unique K _ _ (dconv_mult K f g hf hg) (dconv_mult K g f hg hf)
    (fun p k hp => by rw [LibDirConvPow.dconv_pow K hp, LibDirConvPow.dconv_pow K hp]; exact cv_comm K k _ _)
    x x (Nat.le_refl x) hx

theorem dconv_congr_r (f g g' : Nat → R) (h : ∀ y, 0 < y → g y = g' y) :
    ∀ x, 0 < x → dconv K f g x = dconv K f g' x := fun x hx => by
  unfold dconv
  apply sum_ext_mem (toSemi K); intro d hd
  have ⟨h1, hdv⟩ := LibDivs.mem_divs hd
  show K.mul _ (g (LibDivSum.cof x d)) = K.mul _ (g' (LibDivSum.cof x d))
  rw [h _ (LibDivSum.cof_pos hx h1 hdv)]

/-- **(f ⋆ 1) ⋆ μ = f.** -/
theorem invert_zeta (f : Nat → R) (hf : Mult K f) (h1 : f 1 = K.one) :
    ∀ x, 0 < x → dconv K (dconv K f (LibDivFun.one1 K)) (LibMobius.mu K) x = f x := fun x hx => by
  rw [LibDirAssoc.dconv_assoc K _ _ _ hf (LibDivFun.one1_mult K) (LibDirMobius.mu_mult K) x hx,
    dconv_congr_r K f _ _ (LibDirAssoc.one_mobius K) x hx]
  exact LibDirAssoc.dconv_unit K f hf h1 x hx

/-- **(f ⋆ μ) ⋆ 1 = f.** -/
theorem invert_mu (f : Nat → R) (hf : Mult K f) (h1 : f 1 = K.one) :
    ∀ x, 0 < x → dconv K (dconv K f (LibMobius.mu K)) (LibDivFun.one1 K) x = f x := fun x hx => by
  rw [LibDirAssoc.dconv_assoc K _ _ _ hf (LibDirMobius.mu_mult K) (LibDivFun.one1_mult K) x hx,
    dconv_congr_r K f _ _ (fun y hy => (dconv_comm_m K _ _ (LibDirMobius.mu_mult K) (LibDivFun.one1_mult K) y hy).trans
      (LibDirAssoc.one_mobius K y hy)) x hx]
  exact LibDirAssoc.dconv_unit K f hf h1 x hx

/-- Jordan φ_k = id^k ⋆ μ. -/
def jphi (k : Nat) : Nat → R := dconv K (LibDivFun.idk K k) (LibMobius.mu K)

theorem idk_one (k : Nat) : LibDivFun.idk K k 1 = K.one := by
  show pw K (K.add K.one K.zero) k = K.one
  rw [show K.add K.one K.zero = K.one from by lib_ring, LibTPHomogOnes.pw_one]

theorem jphi_mult (k : Nat) : Mult K (jphi K k) := dconv_mult K _ _ (LibDivFun.idk_mult K k) (LibDirMobius.mu_mult K)

/-- **Gauss–Jordan: Σ_{d ∣ n} φ_k(d) = n^k.** -/
theorem jordan_gauss (k : Nat) : ∀ x, 0 < x → dconv K (jphi K k) (LibDivFun.one1 K) x = LibDivFun.idk K k x :=
  invert_mu K _ (LibDivFun.idk_mult K k) (idk_one K k)

end LibDirInvert

#print axioms LibDirInvert.dconv_comm_m
#print axioms LibDirInvert.invert_zeta
#print axioms LibDirInvert.invert_mu
#print axioms LibDirInvert.jordan_gauss

#print axioms LibDirInvert.dconv_congr_r
#print axioms LibDirInvert.idk_one
#print axioms LibDirInvert.jphi_mult
