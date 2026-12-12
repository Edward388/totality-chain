/-
  lib/ASigmaPrime2.lean — T46 shared library (for agent1/agent2 (primality via divisor functions)):
    sig_of_prime    p prime:  σ(p) = p + 1
    sig_prime_iff   n ≥ 2:  n prime ↔ σ(n) = n + 1
    tau_prime_of    n ≥ 2, τ(n) = 2  ⇒  n prime
    tau_prime_iff   n ≥ 2:  n prime ↔ τ(n) = 2
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ASigmaPrime

namespace LibASigmaPrime2
open DetChain LibInt LibSum LibARSPos LibADconvGe LibDivs LibASigmaPrime

theorem sig_of_prime {p : Nat} (hp : LibPrimePow.Prime p) : LibDivFun.sig intR 1 p = (p : Int) + 1 := by
  rw [LibASigmaRec.sigk_p hp, LibASym2Prime.pow_one']
  generalize (p : Int) = P; lib_int

theorem sig_prime_iff (m : Nat) :
    LibPrimePow.Prime (m + 2) ↔ LibDivFun.sig intR 1 (m + 2) = (((m + 2) : Nat) : Int) + 1 :=
  ⟨sig_of_prime, sig_prime_of m⟩

theorem tau_prime_of (m : Nat) (hs : LibARamGlobal.tau (m + 2) = 2) : LibPrimePow.Prime (m + 2) := by
  refine ⟨Nat.succ_lt_succ (Nat.succ_pos m), fun d hd => ?_⟩
  cases Nat.decEq d 1 with
  | isTrue h1 => exact Or.inl h1
  | isFalse h1 =>
    cases Nat.decEq d (m + 2) with
    | isTrue h2 => exact Or.inr h2
    | isFalse h2 =>
      exfalso
      have hd1 : 1 ≤ d := by
        cases d with
        | zero => obtain ⟨c, hc⟩ := hd; rw [Nat.zero_mul] at hc; exact Nat.noConfusion hc
        | succ k => exact Nat.succ_le_succ (Nat.zero_le k)
      have hle : d ≤ m + 2 := LibOrd.le_of_dvd' (Nat.zero_lt_succ _) hd
      have hlt : d ≤ m + 1 := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hle h2)
      have hdm : d ∈ divsUpTo (m + 2) (m + 1) := divsUpTo_of hd1 hlt hd
      have h1m : 1 ∈ divsUpTo (m + 2) (m + 1) :=
        divsUpTo_of (Nat.le_refl 1) (Nat.succ_le_succ (Nat.zero_le m)) ⟨m + 2, (Nat.one_mul _).symm⟩
      let F := fun t => intR.mul (LibARamGlobal.one1 t) (LibARamGlobal.one1 (LibDivSum.cof (m + 2) t))
      have hnn : ∀ t, NN (F t) := fun t => ⟨1, rfl⟩
      obtain ⟨R, ⟨N, hN⟩, e⟩ := nn_sum_ge_two F hnn _ 1 d (fun h => h1 h.symm) h1m hdm
      have hs2 : LibARamGlobal.tau (m + 2) = F 1 + F d + R + F (m + 2) := by
        show LibDirConv.dconv intR LibARamGlobal.one1 LibARamGlobal.one1 (m + 2) = _
        unfold LibDirConv.dconv
        rw [LibASigmaGe2.divs_split (m + 1), sum_append, e]
        show F 1 + F d + R + (F (m + 2) + 0) = _
        generalize F 1 + F d + R = A; generalize F (m + 2) = B; lib_int
      rw [hs2, hN] at hs
      have h3 : (((1 + N : Nat)) : Int) = 0 := by
        show (1 : Int) + (N : Int) = 0
        have hs' : (1 : Int) * 1 + 1 * 1 + (N : Int) + 1 * 1 = 2 := hs
        generalize (N : Int) = M at hs' ⊢
        have : (1 : Int) + M = ((1 : Int) * 1 + 1 * 1 + M + 1 * 1) - 2 := by lib_int
        rw [this, hs']; rfl
      exact ne_zero_sum (Nat.le_refl 1) (Int.ofNat.inj h3)

theorem tau_prime_iff (m : Nat) : LibPrimePow.Prime (m + 2) ↔ LibARamGlobal.tau (m + 2) = 2 :=
  ⟨fun hp => by
    have h := LibARamGlobal.tau_pow hp 1; rw [LibASym2Prime.pow_one'] at h; rw [h]; rfl,
   tau_prime_of m⟩

end LibASigmaPrime2

#print axioms LibASigmaPrime2.sig_of_prime
#print axioms LibASigmaPrime2.sig_prime_iff
#print axioms LibASigmaPrime2.tau_prime_of
#print axioms LibASigmaPrime2.tau_prime_iff
