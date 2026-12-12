/-
  lib/AFusionPos.lean — T46 shared library (for agent3 (positivity of fused heat lists) / agent1 (Hecke T_{p^a}T_{p^b})):
    ind_nn       ind a b ≥ 0
    wt_nn        p ≥ 0  ⇒  every fusion weight wt(p; i, r, c) ≥ 0
    sr_nn        a finite sum of nonnegative terms is nonnegative
    fused_nn     p ≥ 0, x_c ≥ 0 for all c  ⇒  Σ_c wt(p; i, r, c) x_c ≥ 0
  Here "≥ 0" is NN z := ∃ N : Nat, z = N (no Int order lemmas).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.AFusionCount
import lib.ADconvGe

namespace LibAFusionPos
open LibInt LibASU2Exp LibAFusion LibARSPos LibADconvGe LibAFusionCount

theorem ind_nn (a b : Nat) : NN (ind a b) := by
  unfold ind
  cases Nat.beq a b with
  | true => exact ⟨1, rfl⟩
  | false => exact ⟨0, rfl⟩

theorem wt_nn {p : Int} (hp : NN p) : ∀ i r c, NN (wt p i r c)
  | 0, r, c => ind_nn c r
  | i + 1, r, c => nn_add (ind_nn c (r + 2 * (i + 1))) (LibASym2PosAll.nn_mul hp (wt_nn hp i r c))

theorem sr_nn (f : Nat → Int) (hf : ∀ c, NN (f c)) : ∀ N, NN (sr f N)
  | 0 => ⟨0, rfl⟩
  | N + 1 => nn_add (sr_nn f hf N) (hf N)

/-- **Fusion of nonnegative data is nonnegative.** -/
theorem fused_nn {p : Int} (hp : NN p) (x : Nat → Int) (hx : ∀ c, NN (x c)) (i r : Nat) :
    NN (S p x i r) :=
  sr_nn _ (fun c => LibASym2PosAll.nn_mul (wt_nn hp i r c) (hx c)) _

end LibAFusionPos

#print axioms LibAFusionPos.ind_nn
#print axioms LibAFusionPos.wt_nn
#print axioms LibAFusionPos.sr_nn
#print axioms LibAFusionPos.fused_nn
