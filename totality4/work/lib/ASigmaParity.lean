/-
  lib/ASigmaParity.lean — T46 shared library (for agent1/agent2 (parity of divisor sums)):
    geo_par        P = 2R + 1 ≥ 0:  geo(P, e) = (e + 1) + 2 Z with Z ≥ 0
    geo_even_base  P = 2R:  geo(P, e) = 1 + 2 Z with Z ≥ 0
    sig_odd_pp     p odd prime:  σ_k(p^e) = (e + 1) + 2 Z          (σ_k(p^e) ≡ e + 1 mod 2)
    odd_pow        (2R + 1)^k is odd
    sig_two_pp     σ_(k+1)(2^e) = 1 + 2 Z                          (odd)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ASigmaStep

namespace LibASigmaParity
open DetChain LibInt LibARSPos LibADconvGe LibAFusionCount LibAFusionSigmaK

theorem geo_par (R : Int) (hR : NN R) : ∀ e, ∃ Z, NN Z ∧ geo (2 * R + 1) e = ((e + 1 : Nat) : Int) + 2 * Z
  | 0 => ⟨0, ⟨0, rfl⟩, rfl⟩
  | e + 1 => by
    obtain ⟨Z, hZ, h⟩ := geo_par R hR e
    refine ⟨R * (((e + 1 : Nat) : Int) + 2 * Z) + Z,
      nn_add (LibASym2PosAll.nn_mul hR (nn_add ⟨e + 1, rfl⟩ (LibASym2PosAll.nn_mul ⟨2, rfl⟩ hZ))) hZ, ?_⟩
    show 1 + (2 * R + 1) * geo (2 * R + 1) e = (((e + 1 : Nat) : Int) + 1) + _
    rw [h]
    generalize ((e + 1 : Nat) : Int) = E; generalize R = X; generalize Z = Y; lib_int

theorem geo_even_base (R : Int) (hR : NN R) : ∀ e, ∃ Z, NN Z ∧ geo (2 * R) e = 1 + 2 * Z
  | 0 => ⟨0, ⟨0, rfl⟩, rfl⟩
  | e + 1 => by
    obtain ⟨Z, hZ, h⟩ := geo_even_base R hR e
    refine ⟨R * (1 + 2 * Z), LibASym2PosAll.nn_mul hR (nn_add ⟨1, rfl⟩ (LibASym2PosAll.nn_mul ⟨2, rfl⟩ hZ)), ?_⟩
    show 1 + 2 * R * geo (2 * R) e = _
    rw [h]; generalize R = X; generalize Z = Y; lib_int

theorem odd_pow (R : Nat) : ∀ k, ∃ S : Nat, (2 * R + 1) ^ k = 2 * S + 1
  | 0 => ⟨0, rfl⟩
  | k + 1 => by
    obtain ⟨S, hS⟩ := odd_pow R k
    refine ⟨S * (2 * R + 1) + R, ?_⟩
    show (2 * R + 1) ^ k * (2 * R + 1) = _
    rw [hS]; generalize R = A; generalize S = B; lib_nat

theorem sig_odd_pp {p : Nat} (hp : LibPrimePow.Prime p) (hodd : ¬ 2 ∣ p) (k e : Nat) :
    ∃ Z, NN Z ∧ LibDivFun.sig intR k (p ^ e) = ((e + 1 : Nat) : Int) + 2 * Z := by
  obtain ⟨R, hR⟩ : ∃ R, p = 2 * R + 1 := by
    have h := LibMod.spec 2 p
    have hl := LibMod.md_lt (n := 2) (by decide) p
    cases hm : LibMod.md 2 p with
    | zero => rw [hm] at h; exact absurd ⟨LibMod.dv 2 p, h⟩ hodd
    | succ j =>
      cases j with
      | zero => exact ⟨LibMod.dv 2 p, by rw [hm] at h; exact h⟩
      | succ j => rw [hm] at hl; exact absurd (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hl)) (Nat.not_lt_zero j)
  obtain ⟨S, hS⟩ := odd_pow R k
  rw [sigk_geo hp, hR, hS]
  show ∃ Z, NN Z ∧ geo (2 * (S : Int) + 1) e = _
  exact geo_par (S : Int) ⟨S, rfl⟩ e

theorem sig_two_pp (k e : Nat) : ∃ Z, NN Z ∧ LibDivFun.sig intR (k + 1) (2 ^ e) = 1 + 2 * Z := by
  rw [sigk_geo LibMultUnique.prime2]
  have h : ((2 ^ (k + 1) : Nat) : Int) = 2 * ((2 ^ k : Nat) : Int) := by
    show ((2 ^ k : Nat) : Int) * 2 = _
    generalize ((2 ^ k : Nat) : Int) = X; lib_int
  rw [h]; exact geo_even_base _ ⟨2 ^ k, rfl⟩ e

end LibASigmaParity

#print axioms LibASigmaParity.geo_par
#print axioms LibASigmaParity.geo_even_base
#print axioms LibASigmaParity.odd_pow
#print axioms LibASigmaParity.sig_odd_pp
#print axioms LibASigmaParity.sig_two_pp
