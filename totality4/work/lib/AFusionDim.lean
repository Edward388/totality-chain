/-
  lib/AFusionDim.lean — T46 shared library (for agent3 (SU(2) fusion: dimension count) / agent1 (Hecke T_{p^a} at t = 2)):
    v_dim        V_n(2, 1) = n + 1                       (character of the (n+1)-dimensional irrep at the identity)
    v_negdim     V_n(−2, 1) = (−1)^n (n + 1)             (character at the central element −1)
    fusion_dim   (a + 1)(a + r + 1) = Σ_c wt(1; a, r, c) · (c + 1)        (Clebsch–Gordan dimension count)
    fusion_neg   (−1)^a (a+1) · (−1)^(a+r) (a+r+1) = Σ_c wt(1; a, r, c) · (−1)^c (c + 1)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.AFusion2

namespace LibAFusionDim
open LibInt LibAVPoly LibAWeil LibAHeckeRel LibASU2Exp LibAFusion

theorem v_dim_pair : ∀ n, V 2 1 n = ((n + 1 : Nat) : Int) ∧ V 2 1 (n + 1) = ((n + 2 : Nat) : Int)
  | 0 => ⟨rfl, rfl⟩
  | n + 1 => by
    obtain ⟨h0, h1⟩ := v_dim_pair n
    refine ⟨h1, ?_⟩
    show 2 * V 2 1 (n + 1) - 1 * V 2 1 n = ((n + 3 : Nat) : Int)
    rw [h0, h1]
    show 2 * (((n : Nat) : Int) + 2) - 1 * (((n : Nat) : Int) + 1) = ((n : Nat) : Int) + 3
    generalize ((n : Nat) : Int) = N; lib_int

theorem v_dim (n : Nat) : V 2 1 n = ((n + 1 : Nat) : Int) := (v_dim_pair n).1

theorem v_negdim_pair : ∀ n, V (-2) 1 n = powZ (-1) n * ((n + 1 : Nat) : Int) ∧
    V (-2) 1 (n + 1) = powZ (-1) (n + 1) * ((n + 2 : Nat) : Int)
  | 0 => ⟨rfl, rfl⟩
  | n + 1 => by
    obtain ⟨h0, h1⟩ := v_negdim_pair n
    refine ⟨h1, ?_⟩
    show -2 * V (-2) 1 (n + 1) - 1 * V (-2) 1 n = (-1) * ((-1) * powZ (-1) n) * ((n + 3 : Nat) : Int)
    rw [h0, h1]
    show -2 * ((-1) * powZ (-1) n * (((n : Nat) : Int) + 2)) - 1 * (powZ (-1) n * (((n : Nat) : Int) + 1)) =
      (-1) * ((-1) * powZ (-1) n) * (((n : Nat) : Int) + 3)
    generalize ((n : Nat) : Int) = N; generalize powZ (-1 : Int) n = S; lib_int

theorem v_negdim (n : Nat) : V (-2) 1 n = powZ (-1) n * ((n + 1 : Nat) : Int) := (v_negdim_pair n).1

theorem sr_congr (f g : Nat → Int) (h : ∀ c, f c = g c) : ∀ N, sr f N = sr g N
  | 0 => rfl
  | N + 1 => by show sr f N + f N = sr g N + g N; rw [sr_congr f g h N, h N]

/-- **Clebsch–Gordan dimension count.** -/
theorem fusion_dim (a r : Nat) :
    ((a + 1 : Nat) : Int) * ((a + r + 1 : Nat) : Int) =
      sr (fun c => wt 1 a r c * ((c + 1 : Nat) : Int)) (r + 2 * a + 1) := by
  have h := v_fusion 2 1 a r
  rw [v_dim, v_dim, sr_congr _ _ (fun c => by rw [v_dim]) _] at h
  exact h

theorem fusion_neg (a r : Nat) :
    powZ (-1) a * ((a + 1 : Nat) : Int) * (powZ (-1) (a + r) * ((a + r + 1 : Nat) : Int)) =
      sr (fun c => wt 1 a r c * (powZ (-1) c * ((c + 1 : Nat) : Int))) (r + 2 * a + 1) := by
  have h := v_fusion (-2) 1 a r
  rw [v_negdim, v_negdim, sr_congr _ _ (fun c => by rw [v_negdim]) _] at h
  exact h

end LibAFusionDim

#print axioms LibAFusionDim.v_dim_pair
#print axioms LibAFusionDim.v_dim
#print axioms LibAFusionDim.v_negdim_pair
#print axioms LibAFusionDim.v_negdim
#print axioms LibAFusionDim.sr_congr
#print axioms LibAFusionDim.fusion_dim
#print axioms LibAFusionDim.fusion_neg
