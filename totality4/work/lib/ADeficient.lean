/-
  lib/ADeficient.lean — T46 shared library (for agent1/agent2 (divisor sums: prime powers are deficient)):
    geo_def          geo(Q+2, e) + 1 + R = 2 (Q+2)^e with R ≥ 0
    deficient_pp     p prime:  σ(p^e) + 1 + R = 2 p^e with R ≥ 0        (σ(p^e) < 2 p^e)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ASigmaPrime2

namespace LibADeficient
open DetChain LibInt LibARSPos LibADconvGe LibAFusionCount

theorem geo_def (Q : Nat) : ∀ e, ∃ R, NN R ∧
    geo (((Q + 2) : Nat) : Int) e + 1 + R = 2 * ((((Q + 2) ^ e) : Nat) : Int)
  | 0 => ⟨0, ⟨0, rfl⟩, rfl⟩
  | e + 1 => by
    obtain ⟨R, hR, ih⟩ := geo_def Q e
    refine ⟨(Q : Int) + (((Q + 2) : Nat) : Int) * R, nn_add ⟨Q, rfl⟩ (LibASym2PosAll.nn_mul ⟨Q + 2, rfl⟩ hR), ?_⟩
    show 1 + (((Q + 2) : Nat) : Int) * geo (((Q + 2) : Nat) : Int) e + 1 + ((Q : Int) + (((Q + 2) : Nat) : Int) * R) =
      2 * (((((Q + 2) ^ e) : Nat) : Int) * (((Q + 2) : Nat) : Int))
    rw [show 2 * (((((Q + 2) ^ e) : Nat) : Int) * (((Q + 2) : Nat) : Int)) =
      (2 * ((((Q + 2) ^ e) : Nat) : Int)) * (((Q + 2) : Nat) : Int) by
        generalize ((((Q + 2) ^ e) : Nat) : Int) = A; generalize (((Q + 2) : Nat) : Int) = B; lib_int, ← ih]
    show 1 + ((Q : Int) + 2) * geo (((Q + 2) : Nat) : Int) e + 1 + ((Q : Int) + ((Q : Int) + 2) * R) =
      (geo (((Q + 2) : Nat) : Int) e + 1 + R) * ((Q : Int) + 2)
    generalize geo (((Q + 2) : Nat) : Int) e = G; generalize (Q : Int) = X; generalize R = Y; lib_int

/-- **Prime powers are deficient.** -/
theorem deficient_pp {p : Nat} (hp : LibPrimePow.Prime p) (e : Nat) :
    ∃ R, NN R ∧ LibDivFun.sig intR 1 (p ^ e) + 1 + R = 2 * ((p ^ e : Nat) : Int) := by
  obtain ⟨Q, hQ⟩ : ∃ Q, p = Q + 2 := by
    obtain ⟨Q, hQ⟩ := Nat.le.dest hp.1
    exact ⟨Q, by rw [← hQ, Nat.add_comm]⟩
  rw [LibAFusionSigmaK.sigk_geo hp, LibASym2Prime.pow_one']
  rw [hQ]; exact geo_def Q e

end LibADeficient

#print axioms LibADeficient.geo_def
#print axioms LibADeficient.deficient_pp
