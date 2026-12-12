/-
  lib/ASigmaMono.lean — T46 shared library (for agent1/agent2 (divisor functions: monotonicity)):
    geo_nn         P ≥ 0 ⇒ geo(P, e) ≥ 0
    geo_mono       P ≥ 0 ⇒ geo(P, a + r) = geo(P, a) + R, R ≥ 0
    sigk_pp_mono   p prime:  σ_k(p^a) ≤ σ_k(p^(a+r))
    sigk_cop_mono  0 < d, 0 < m, gcd(d, m) = 1:  σ_k(d) ≤ σ_k(d m)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ASigmaClosed

namespace LibASigmaMono
open DetChain LibInt LibARSPos LibADconvGe LibAFusionCount

theorem geo_nn {P : Int} (hP : NN P) : ∀ e, NN (geo P e)
  | 0 => ⟨1, rfl⟩
  | e + 1 => nn_add ⟨1, rfl⟩ (LibASym2PosAll.nn_mul hP (geo_nn hP e))

theorem geo_mono {P : Int} (hP : NN P) : ∀ a r, ∃ R, NN R ∧ geo P (a + r) = geo P a + R
  | 0, r => by
    rw [Nat.zero_add]
    cases r with
    | zero => exact ⟨0, ⟨0, rfl⟩, by show (1 : Int) = 1 + 0; rfl⟩
    | succ r => exact ⟨P * geo P r, LibASym2PosAll.nn_mul hP (geo_nn hP r), rfl⟩
  | a + 1, r => by
    obtain ⟨R, hR, e⟩ := geo_mono hP a r
    refine ⟨P * R, LibASym2PosAll.nn_mul hP hR, ?_⟩
    rw [show a + 1 + r = a + r + 1 by generalize a = A; generalize r = B; lib_nat]
    show 1 + P * geo P (a + r) = 1 + P * geo P a + P * R
    rw [e]; generalize geo P a = G; generalize P = X; generalize R = Y; lib_int

theorem sigk_pp_mono {p : Nat} (hp : LibPrimePow.Prime p) (k a r : Nat) :
    ∃ R, NN R ∧ LibDivFun.sig intR k (p ^ (a + r)) = LibDivFun.sig intR k (p ^ a) + R := by
  rw [LibAFusionSigmaK.sigk_geo hp, LibAFusionSigmaK.sigk_geo hp]
  exact geo_mono ⟨p ^ k, rfl⟩ a r

theorem sigk_cop_mono (k : Nat) {d m : Nat} (hd : 0 < d) (hm : 0 < m) (hc : ∀ x, x ∣ d → x ∣ m → x = 1) :
    ∃ R, NN R ∧ LibDivFun.sig intR k (d * m) = LibDivFun.sig intR k d + R := by
  rw [LibASigmaHecke.sig_mul_cop k hd hm hc]
  obtain ⟨S, ⟨N, hN⟩, e⟩ := LibASigmaGe.sigk_ge_one k hm
  obtain ⟨D, hD⟩ := LibASigmaSub.sig_nn k d
  refine ⟨LibDivFun.sig intR k d * S, LibASym2PosAll.nn_mul ⟨D, hD⟩ ⟨N, hN⟩, ?_⟩
  rw [e]; generalize LibDivFun.sig intR k d = X; generalize S = Y; lib_int

end LibASigmaMono

#print axioms LibASigmaMono.geo_nn
#print axioms LibASigmaMono.geo_mono
#print axioms LibASigmaMono.sigk_pp_mono
#print axioms LibASigmaMono.sigk_cop_mono
