/-
  lib/DirCMultInv.lean — T46 shared library, cycle 833 (G821–G823): Liouville-type functions and the Dirichlet inverse of completely multiplicative functions.

    gs_neg_even, gs_neg_odd   Σ_{j≤k} (−1)^j = 1 (k even), 0 (k odd)
    lam_even, lam_odd         completely multiplicative λ, λ(p) = −1 ⇒ (λ ⋆ 1)(p^{2m}) = 1, (λ ⋆ 1)(p^{2m+1}) = 0
    cv_geom_inv               g₀ = 1, g₁ = −a, g_{j+2} = 0 ⇒ (a^·) ∗ g = δ
    cmult_inv                 α completely multiplicative ⇒ α ⋆ (μα) = δ
  Lean 4 core only, no axioms.
-/
import lib.DirInvert
import lib.HeckeSigma

namespace LibDirCMultInv
open DetChain LibRing LibSum LibNewton LibCvAlg LibPrimePow LibDirConv LibHeckeSigma

variable {R : Type} (K : CRing R)

theorem gs_neg : ∀ m, gs K (K.neg K.one) (2 * m) = K.one ∧ gs K (K.neg K.one) (2 * m + 1) = K.zero
  | 0 => by
    refine ⟨gs_zero K _, ?_⟩
    rw [gs_succ, gs_zero]; lib_ring
  | m + 1 => by
    have ⟨_, ih1⟩ := gs_neg m
    have e1 : gs K (K.neg K.one) (2 * (m + 1)) = K.one := by
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 from rfl, gs_succ, ih1]; lib_ring
    refine ⟨e1, ?_⟩
    rw [gs_succ, e1]; lib_ring

theorem lam_pp (lam : Nat → R) (hl : LibDirTwist.CMult K lam) {p : Nat} (hp : Prime p) (hlp : lam p = K.neg K.one) (k : Nat) :
    dconv K lam (LibDivFun.one1 K) (p ^ k) = gs K (K.neg K.one) k := by
  rw [LibDirConvPow.dconv_pow K hp]
  exact cv_ext K k _ _ _ _ (fun j => by rw [LibDirTwist.cmult_pow K lam hl p j, hlp]) (fun _ => rfl)

theorem lam_even (lam : Nat → R) (hl : LibDirTwist.CMult K lam) {p : Nat} (hp : Prime p) (hlp : lam p = K.neg K.one) (m : Nat) :
    dconv K lam (LibDivFun.one1 K) (p ^ (2 * m)) = K.one := by rw [lam_pp K lam hl hp hlp]; exact (gs_neg K m).1

theorem lam_odd (lam : Nat → R) (hl : LibDirTwist.CMult K lam) {p : Nat} (hp : Prime p) (hlp : lam p = K.neg K.one) (m : Nat) :
    dconv K lam (LibDivFun.one1 K) (p ^ (2 * m + 1)) = K.zero := by rw [lam_pp K lam hl hp hlp]; exact (gs_neg K m).2

theorem cv_pw_succ (a : R) (g : Nat → R) (k : Nat) :
    cv K (pw K a) g (k + 1) = K.add (g (k + 1)) (K.mul a (cv K (pw K a) g k)) := by
  show K.add (K.mul K.one (g (k + 1))) (cv K (fun j => pw K a (j + 1)) g k) = _
  rw [cv_ext K k (fun j => pw K a (j + 1)) (fun j => K.mul a (pw K a j)) g g (fun j => by
      show K.mul (pw K a j) a = K.mul a (pw K a j); exact K.mul_comm _ _) (fun _ => rfl), cv_smul_l]
  generalize K.mul a (cv K (pw K a) g k) = v; generalize g (k + 1) = w; lib_ring

/-- **(a^·) ∗ (1, −a, 0, 0, …) = δ.** -/
theorem cv_geom_inv (a : R) (g : Nat → R) (h0 : g 0 = K.one) (h1 : g 1 = K.neg a) (h2 : ∀ j, g (j + 2) = K.zero) :
    ∀ k, cv K (pw K a) g k = dl K K.one k
  | 0 => by show K.mul K.one (g 0) = K.one; rw [h0]; lib_ring
  | 1 => by
    rw [cv_pw_succ, cv_geom_inv a g h0 h1 h2 0, h1]
    show K.add (K.neg a) (K.mul a K.one) = K.zero; lib_ring
  | k + 2 => by
    rw [cv_pw_succ, cv_geom_inv a g h0 h1 h2 (k + 1), h2]
    show K.add K.zero (K.mul a K.zero) = K.zero; lib_ring

def muA (α : Nat → R) (n : Nat) : R := K.mul (LibMobius.mu K n) (α n)

theorem muA_mult (α : Nat → R) (hα : LibDirTwist.CMult K α) : Mult K (muA K α) := fun a b ha hb hc => by
  show K.mul (LibMobius.mu K (a * b)) (α (a * b)) = K.mul (K.mul (LibMobius.mu K a) (α a)) (K.mul (LibMobius.mu K b) (α b))
  rw [LibDirMobius.mu_mult K a b ha hb hc, hα.2]
  generalize LibMobius.mu K a = x; generalize LibMobius.mu K b = y; generalize α a = u; generalize α b = v; lib_ring

/-- **α ⋆ (μα) = δ.** -/
theorem cmult_inv (α : Nat → R) (hα : LibDirTwist.CMult K α) :
    ∀ x, 0 < x → dconv K α (muA K α) x = LibDirInverse.ed K x := fun x hx =>
  LibMultUnique.mult_unique K _ _ (dconv_mult K α _ (LibDirTwist.cmult_mult K α hα) (muA_mult K α hα)) (LibDirInverse.ed_mult K)
    (fun p k hp => by
      rw [LibDirConvPow.dconv_pow K hp, LibDirInverse.ed_pow K hp,
        cv_ext K k _ (pw K (α p)) _ (fun j => muA K α (p ^ j)) (fun j => LibDirTwist.cmult_pow K α hα p j) (fun _ => rfl)]
      apply cv_geom_inv
      · show K.mul (LibMobius.mu K 1) (α 1) = K.one; rw [LibMobius.mu_one, hα.1]; lib_ring
      · show K.mul (LibMobius.mu K (p ^ 1)) (α (p ^ 1)) = K.neg (α p)
        rw [LibDirMobius.pow1, LibMobiusPrime.mu_prime K hp]; generalize α p = v; lib_ring
      · intro j; show K.mul (LibMobius.mu K (p ^ (j + 1 + 1))) _ = K.zero
        rw [LibMobiusPow.mu_pow K hp j]; generalize α (p ^ (j + 1 + 1)) = v; lib_ring)
    x x (Nat.le_refl x) hx

end LibDirCMultInv

#print axioms LibDirCMultInv.lam_even
#print axioms LibDirCMultInv.lam_odd
#print axioms LibDirCMultInv.cmult_inv

#print axioms LibDirCMultInv.gs_neg
#print axioms LibDirCMultInv.lam_pp
#print axioms LibDirCMultInv.cv_pw_succ
#print axioms LibDirCMultInv.cv_geom_inv
#print axioms LibDirCMultInv.muA_mult
