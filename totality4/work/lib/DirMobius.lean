/-
  lib/DirMobius.lean — T46 shared library, cycle 779 (G706): local polynomial of GL1 = Möbius function (ζ(s)⁻¹ = Σ μ(n) n^{−s}).

    mu_mult        LibMobius.mu is multiplicative
    pow1           p^1 = p
    mobius_local   multiplicative g, g(p^j) = (−1)^j c_j((1)) ⇒ g = μ   (all n > 0)
    zeta_mobius    a_{(1)} ⋆ μ = δ (all n > 0)  — combined with DirInverse
  Lean 4 core only, no axioms.
-/
import lib.DirGL2
import lib.MobiusMul
import lib.MobiusPrime

namespace LibDirMobius
open DetChain LibRing LibNewton LibTPoly LibTPInv LibTPDirichlet LibPrimePow

variable {R : Type} (K : CRing R)

theorem mu_mult : LibDirConv.Mult K (LibMobius.mu K) := fun a b ha hb hc =>
  LibMobiusMul.mu_mul K (a * b + 1) a b (Nat.lt_succ_self _) ha hb hc

theorem pow1 (p : Nat) : p ^ 1 = p := Nat.one_mul p

theorem mu_pp {p : Nat} (hp : Prime p) : ∀ k,
    LibMobius.mu K (p ^ k) = K.mul (LibDet.sg K k) (LibCharPolyC.c K k 1 (fun _ _ => K.one))
  | 0 => by rw [LibCharPolyC.c0]; show K.one = K.mul K.one K.one; lib_ring
  | 1 => by
    rw [pow1, LibMobiusPrime.mu_prime K hp, LibCharPolyC.c1]
    show K.neg K.one = K.mul (K.mul K.one (K.neg K.one)) (K.add K.one K.zero); lib_ring
  | k + 2 => by
    rw [LibCoefMult.c_vanish K 1 _ (k + 2) (Nat.succ_lt_succ (Nat.zero_lt_succ k)), LibMobiusPow.mu_pow K hp k]
    generalize LibDet.sg K (k + 2) = s; lib_ring

/-- **Local polynomial of GL1 (A_p = (1)) = Möbius.** -/
theorem mobius_local (g : Nat → R) (hg : LibDirConv.Mult K g)
    (hgl : ∀ p j, Prime p → g (p ^ j) = K.mul (LibDet.sg K j) (LibCharPolyC.c K j 1 (fun _ _ => K.one))) :
    ∀ x, 0 < x → g x = LibMobius.mu K x := fun x hx =>
  LibMultUnique.mult_unique K g (LibMobius.mu K) hg (mu_mult K)
    (fun p k hp => (hgl p k hp).trans (mu_pp K hp k).symm) x x (Nat.le_refl x) hx

/-- **ζ ⋆ μ = δ.** -/
theorem zeta_mobius (f : Nat → R) (hf : LibDirConv.Mult K f)
    (hfl : ∀ p j N, Prime p → j ≤ N → f (p ^ j) = coeff K N (tinv K N (Dm K N 1 (fun _ _ => K.one))) j) :
    ∀ x, 0 < x → LibDirConv.dconv K f (LibMobius.mu K) x = LibDirInverse.ed K x :=
  LibDirInverse.inv_euler K 1 (fun _ _ _ => K.one) f (LibMobius.mu K) hf (mu_mult K) hfl (fun p j hp => mu_pp K hp j)

end LibDirMobius

#print axioms LibDirMobius.mobius_local
#print axioms LibDirMobius.zeta_mobius

#print axioms LibDirMobius.mu_mult
#print axioms LibDirMobius.pow1
#print axioms LibDirMobius.mu_pp
