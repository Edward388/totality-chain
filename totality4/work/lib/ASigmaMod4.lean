/-
  lib/ASigmaMod4.lean — T46 shared library (for agent1/agent2 (Euler's form of odd perfect numbers)):
    geo_m41      P = 4R + 1:  geo(P, e) = (e + 1) + 4 Z
    geo_m43      P = 4R + 3:  geo(P, 2j) = 1 + 4 Z  and  geo(P, 2j + 1) = 4 Z
    sig_m41      p = 4R + 1 prime:  σ(p^e) ≡ e + 1 (mod 4)
    sig_m43_odd  p = 4R + 3 prime:  4 ∣ σ(p^(2j+1))
    sig_m43_even p = 4R + 3 prime:  σ(p^(2j)) ≡ 1 (mod 4)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ASigmaParity

namespace LibASigmaMod4
open DetChain LibInt LibARSPos LibADconvGe LibAFusionCount LibAFusionSigmaK

theorem geo_m41 (R : Int) (hR : NN R) : ∀ e, ∃ Z, NN Z ∧ geo (4 * R + 1) e = ((e + 1 : Nat) : Int) + 4 * Z
  | 0 => ⟨0, ⟨0, rfl⟩, rfl⟩
  | e + 1 => by
    obtain ⟨Z, hZ, h⟩ := geo_m41 R hR e
    refine ⟨R * (((e + 1 : Nat) : Int) + 4 * Z) + Z,
      nn_add (LibASym2PosAll.nn_mul hR (nn_add ⟨e + 1, rfl⟩ (LibASym2PosAll.nn_mul ⟨4, rfl⟩ hZ))) hZ, ?_⟩
    show 1 + (4 * R + 1) * geo (4 * R + 1) e = (((e + 1 : Nat) : Int) + 1) + _
    rw [h]
    generalize ((e + 1 : Nat) : Int) = E; generalize R = X; generalize Z = Y; lib_int

theorem geo_m43 (R : Int) (hR : NN R) : ∀ j,
    (∃ Z, NN Z ∧ geo (4 * R + 3) (2 * j) = 1 + 4 * Z) ∧ (∃ Z, NN Z ∧ geo (4 * R + 3) (2 * j + 1) = 4 * Z)
  | 0 => ⟨⟨0, ⟨0, rfl⟩, rfl⟩, ⟨R + 1, nn_add hR ⟨1, rfl⟩, by
      show 1 + (4 * R + 3) * 1 = 4 * (R + 1); generalize R = X; lib_int⟩⟩
  | j + 1 => by
    obtain ⟨_, ⟨Z, hZ, h⟩⟩ := geo_m43 R hR j
    have hE : ∃ Z, NN Z ∧ geo (4 * R + 3) (2 * (j + 1)) = 1 + 4 * Z :=
      ⟨(4 * R + 3) * Z, LibASym2PosAll.nn_mul (nn_add (LibASym2PosAll.nn_mul ⟨4, rfl⟩ hR) ⟨3, rfl⟩) hZ, by
        show 1 + (4 * R + 3) * geo (4 * R + 3) (2 * j + 1) = _
        rw [h]; generalize R = X; generalize Z = Y; lib_int⟩
    obtain ⟨W, hW, hw⟩ := hE
    refine ⟨⟨W, hW, hw⟩, ⟨R + 1 + (4 * R + 3) * W,
      nn_add (nn_add hR ⟨1, rfl⟩) (LibASym2PosAll.nn_mul (nn_add (LibASym2PosAll.nn_mul ⟨4, rfl⟩ hR) ⟨3, rfl⟩) hW), ?_⟩⟩
    show 1 + (4 * R + 3) * geo (4 * R + 3) (2 * (j + 1)) = _
    rw [hw]; generalize R = X; generalize W = Y; lib_int

theorem sig_m41 {p R : Nat} (hp : LibPrimePow.Prime p) (hR : p = 4 * R + 1) (e : Nat) :
    ∃ Z, NN Z ∧ LibDivFun.sig intR 1 (p ^ e) = ((e + 1 : Nat) : Int) + 4 * Z := by
  rw [sigk_geo hp, LibASym2Prime.pow_one', hR]
  exact geo_m41 (R : Int) ⟨R, rfl⟩ e

theorem sig_m43_odd {p R : Nat} (hp : LibPrimePow.Prime p) (hR : p = 4 * R + 3) (j : Nat) :
    ∃ Z, NN Z ∧ LibDivFun.sig intR 1 (p ^ (2 * j + 1)) = 4 * Z := by
  rw [sigk_geo hp, LibASym2Prime.pow_one', hR]
  exact (geo_m43 (R : Int) ⟨R, rfl⟩ j).2

theorem sig_m43_even {p R : Nat} (hp : LibPrimePow.Prime p) (hR : p = 4 * R + 3) (j : Nat) :
    ∃ Z, NN Z ∧ LibDivFun.sig intR 1 (p ^ (2 * j)) = 1 + 4 * Z := by
  rw [sigk_geo hp, LibASym2Prime.pow_one', hR]
  exact (geo_m43 (R : Int) ⟨R, rfl⟩ j).1

end LibASigmaMod4

#print axioms LibASigmaMod4.geo_m41
#print axioms LibASigmaMod4.geo_m43
#print axioms LibASigmaMod4.sig_m41
#print axioms LibASigmaMod4.sig_m43_odd
#print axioms LibASigmaMod4.sig_m43_even
