/-
  lib/HSumGe.lean — T46 shared library: lower bounds and monotonicity of Σ_{k ≤ N} h_k (nonnegative entries).

    hsumTo_mono   x_i ≥ 0:  Σ_{k ≤ N} h_k ≤ Σ_{k ≤ N + d} h_k
    hsum_ge       x_i ≥ 0:  1 + p_1 ≤ Σ_{k ≤ N + 1} h_k
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.HSumBound
import lib.HHPow
import lib.Esym2Var

namespace LibHSumGe
open DetChain LibRing LibNewton YMChain LibPascalLC LibHDual LibHHIneq LibHSumBound

variable {R : Type} (K : CRing R) (O : ORing K)

theorem hsumTo_mono (l : List R) (hx : ∀ x, List.Mem x l → O.le K.zero x) (N : Nat) :
    ∀ d, O.le (hsumTo K l N) (hsumTo K l (N + d))
  | 0 => O.le_refl _
  | d + 1 => by
    show O.le _ (K.add (hsumTo K l (N + d)) (hh K l (N + d + 1)))
    exact congr_le K O (by lib_ring) rfl
      (O.add_le_add _ _ _ _ (hsumTo_mono l hx N d) (hh_nn K O l hx (N + d + 1)))

theorem zero_add_ : ∀ n : Nat, 0 + n = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (zero_add_ n)

theorem hsum_ge (l : List R) (hx : ∀ x, List.Mem x l → O.le K.zero x) (N : Nat) :
    O.le (K.add K.one (psum K l 1)) (hsumTo K l (N + 1)) := by
  have h := hsumTo_mono K O l hx 1 N
  have e : hsumTo K l 1 = K.add K.one (psum K l 1) := by
    show K.add (hh K l 0) (hh K l 1) = _
    rw [hh_zero K l, LibHHPow.hh_one K l, LibEsym2Var.esym1_psum K l]
  rw [e] at h
  have e2 : 1 + N = N + 1 := (LibPsumRatio.add_one_comm 0 N).trans (congrArg (· + 1) (zero_add_ N))
  rw [e2] at h
  exact h

end LibHSumGe

#print axioms LibHSumGe.hsumTo_mono
#print axioms LibHSumGe.hsum_ge

#print axioms LibHSumGe.zero_add_
