/-
  lib/DirInvGen.lean — T46 shared library, cycle 839 (G841–G843): general Möbius inversion and uniqueness of the Dirichlet inverse (no multiplicativity hypothesis).

    dconv_congr_l     f = f' (for n > 0) ⇒ f ⋆ g = f' ⋆ g
    invert_zeta_gen   (f ⋆ 1) ⋆ μ = f   (any f)
    invert_mu_gen     (f ⋆ μ) ⋆ 1 = f   (any f)
    inv_unique_gen    g ⋆ f = δ, f ⋆ g' = δ ⇒ g = g'
  Lean 4 core only, no axioms.
-/
import lib.DirAssocGen

namespace LibDirInvGen
open DetChain LibRing LibSum LibDirConv

variable {R : Type} (K : CRing R)

theorem dconv_congr_l (f f' g : Nat → R) (h : ∀ y, 0 < y → f y = f' y) :
    ∀ x, 0 < x → dconv K f g x = dconv K f' g x := fun x _ => by
  unfold dconv
  apply sum_ext_mem (toSemi K); intro d hd
  have ⟨h1, _⟩ := LibDivs.mem_divs hd
  show K.mul (f d) _ = K.mul (f' d) _
  rw [h d h1]

theorem mu_one1 : ∀ y, 0 < y → dconv K (LibMobius.mu K) (LibDivFun.one1 K) y = LibDirInverse.ed K y := fun y hy =>
  (LibDirInvert.dconv_comm_m K _ _ (LibDirMobius.mu_mult K) (LibDivFun.one1_mult K) y hy).trans (LibDirAssoc.one_mobius K y hy)

/-- **(f ⋆ 1) ⋆ μ = f.** -/
theorem invert_zeta_gen (f : Nat → R) : ∀ n, 0 < n → dconv K (dconv K f (LibDivFun.one1 K)) (LibMobius.mu K) n = f n := fun n hn => by
  rw [LibDirAssocGen.dconv_assoc_gen K _ _ _ n hn, LibDirInvert.dconv_congr_r K f _ _ (LibDirAssoc.one_mobius K) n hn]
  exact LibDirBilin.dconv_unit_gen K f n hn

/-- **(f ⋆ μ) ⋆ 1 = f.** -/
theorem invert_mu_gen (f : Nat → R) : ∀ n, 0 < n → dconv K (dconv K f (LibMobius.mu K)) (LibDivFun.one1 K) n = f n := fun n hn => by
  rw [LibDirAssocGen.dconv_assoc_gen K _ _ _ n hn, LibDirInvert.dconv_congr_r K f _ _ (mu_one1 K) n hn]
  exact LibDirBilin.dconv_unit_gen K f n hn

/-- **Uniqueness of the Dirichlet inverse.** -/
theorem inv_unique_gen (f g g' : Nat → R) (hl : ∀ n, 0 < n → dconv K g f n = LibDirInverse.ed K n)
    (hr : ∀ n, 0 < n → dconv K f g' n = LibDirInverse.ed K n) : ∀ n, 0 < n → g n = g' n := fun n hn => by
  have e1 : dconv K (dconv K g f) g' n = g' n := by
    rw [dconv_congr_l K _ _ g' hl n hn]; exact LibDirUnitL.dconv_unit_l K g' n hn
  have e2 : dconv K g (dconv K f g') n = g n := by
    rw [LibDirInvert.dconv_congr_r K g _ _ hr n hn]; exact LibDirBilin.dconv_unit_gen K g n hn
  rw [← e2, ← LibDirAssocGen.dconv_assoc_gen K g f g' n hn, e1]

end LibDirInvGen

#print axioms LibDirInvGen.invert_zeta_gen
#print axioms LibDirInvGen.invert_mu_gen
#print axioms LibDirInvGen.inv_unique_gen

#print axioms LibDirInvGen.dconv_congr_l
#print axioms LibDirInvGen.mu_one1
