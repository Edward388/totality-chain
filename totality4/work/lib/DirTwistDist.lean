/-
  lib/DirTwistDist.lean — T46 shared library, cycle 834 (G826–G828): a completely multiplicative twist distributes over Dirichlet convolution.

    twist_dist    α completely multiplicative ⇒ α(n)·(f ⋆ g)(n) = ((αf) ⋆ (αg))(n)   (f, g arbitrary, n > 0)
    twist_inv     f ⋆ g = δ ⇒ (αf) ⋆ (αg) = δ
    idk_tau       id^k ⋆ id^k = id^k·τ
    idk_inv       id^k ⋆ (μ·id^k) = δ
  Lean 4 core only, no axioms.
-/
import lib.DirCMultInv

namespace LibDirTwistDist
open DetChain LibRing LibSum LibNewton LibCvAlg LibPrimePow LibDirConv

variable {R : Type} (K : CRing R)

def tw (α f : Nat → R) (n : Nat) : R := K.mul (α n) (f n)

/-- **Distributivity of the twist.** -/
theorem twist_dist (α f g : Nat → R) (hα : LibDirTwist.CMult K α) (n : Nat) (hn : 0 < n) :
    K.mul (α n) (dconv K f g n) = dconv K (tw K α f) (tw K α g) n := by
  unfold dconv
  refine (mul_sum (toSemi K) (α n) _ (LibDivs.divs n)).trans (sum_ext_mem (toSemi K) _ _ _ (fun d hd => ?_))
  have ⟨h1, hdv⟩ := LibDivs.mem_divs hd
  show K.mul (α n) (K.mul (f d) (g (LibDivSum.cof n d))) = K.mul (K.mul (α d) (f d)) (K.mul (α (LibDivSum.cof n d)) (g (LibDivSum.cof n d)))
  have e : α n = K.mul (α d) (α (LibDivSum.cof n d)) := by
    have := hα.2 d (LibDivSum.cof n d); rw [LibDivSum.cof_spec h1 hdv] at this; exact this
  rw [e]
  generalize α d = a; generalize α (LibDivSum.cof n d) = b; generalize f d = x; generalize g (LibDivSum.cof n d) = y; lib_ring

/-- **Twisted inverse.** -/
theorem twist_inv (α f g : Nat → R) (hα : LibDirTwist.CMult K α)
    (h : ∀ n, 0 < n → dconv K f g n = LibDirInverse.ed K n) :
    ∀ n, 0 < n → dconv K (tw K α f) (tw K α g) n = LibDirInverse.ed K n := fun n hn => by
  rw [← twist_dist K α f g hα n hn, h n hn]
  cases n with
  | zero => exact absurd hn (Nat.lt_irrefl 0)
  | succ m =>
    cases m with
    | zero => show K.mul (α 1) K.one = K.one; rw [hα.1]; lib_ring
    | succ m' =>
      rw [LibDirInverse.ed_big K (m' + 2) (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le m')))]; lib_ring

theorem idk_cmult (k : Nat) : LibDirTwist.CMult K (LibDivFun.idk K k) :=
  ⟨LibDirInvert.idk_one K k, fun a b => by
    show pw K (castN K (a * b)) k = K.mul (pw K (castN K a) k) (pw K (castN K b) k)
    rw [LibRingZ.castN_mul']; exact LibCentralBinom2.pw_mul K _ _ k⟩

/-- **id^k ⋆ id^k = id^k·τ.** -/
theorem idk_tau (k n : Nat) (hn : 0 < n) :
    dconv K (LibDivFun.idk K k) (LibDivFun.idk K k) n = K.mul (LibDivFun.idk K k n) (LibDivFun.sig K 0 n) := by
  show _ = K.mul (LibDivFun.idk K k n) (dconv K (LibDivFun.idk K 0) (LibDivFun.one1 K) n)
  rw [twist_dist K _ _ _ (idk_cmult K k) n hn]
  apply sum_ext_mem (toSemi K); intro d _
  show K.mul (pw K (castN K d) k) (pw K (castN K (LibDivSum.cof n d)) k)
    = K.mul (K.mul (pw K (castN K d) k) K.one) (K.mul (pw K (castN K (LibDivSum.cof n d)) k) K.one)
  generalize pw K (castN K d) k = a; generalize pw K (castN K (LibDivSum.cof n d)) k = b; lib_ring

/-- **id^k ⋆ (μ·id^k) = δ.** -/
theorem idk_inv (k : Nat) : ∀ n, 0 < n →
    dconv K (LibDivFun.idk K k) (LibDirCMultInv.muA K (LibDivFun.idk K k)) n = LibDirInverse.ed K n :=
  LibDirCMultInv.cmult_inv K _ (idk_cmult K k)

end LibDirTwistDist

#print axioms LibDirTwistDist.twist_dist
#print axioms LibDirTwistDist.twist_inv
#print axioms LibDirTwistDist.idk_tau
#print axioms LibDirTwistDist.idk_inv

#print axioms LibDirTwistDist.idk_cmult
