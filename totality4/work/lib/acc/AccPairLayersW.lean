/-
  lib/acc/AccPairLayersW.lean — T46 shared library, P vs NP cell 5' (round 493, path form of the layered block-pair
  bound). cnt l g = number of the k blocks that gate g of layer l reaches (AccPairLayers.reachL). One layer up it is
  at most the blocks touched directly plus the sum over nonzero wires of the lower gates' counts (cnt_succ_le); with
  every top gate reaching at most F blocks, k*k <= k + F * sum over top gates of cnt (dep_layers_fkF). Unrolling
  cnt_succ_le bounds cnt by input-to-gate paths.
    cnt, cnt_succ_le, dep_layers_fkF
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccPairLayers
namespace LibAccPairLayersW
set_option autoImplicit false
open LibMod
open LibAccDep2Sep (gsum gsum_congr)
open LibAccHashSum (gsum_add gsum_swap)
open LibAccHashCnt (ind)
open LibAccHashAvg (gsum_le gsum_mul)
open LibAccPairTouch (anyT)
open LibAccPairCount (pair_countF)
open LibAccPairWire (ind_or ind_any)
open LibAccPairWire3 (ind_and2)
open LibAccPairModM (tchM fkM fk_embM)
open LibAccPairModM3 (nzM)
open LibAccPairLayers (reachL CL pair_layers)

def cnt (m k : Nat) (R : Nat → Nat) (A CW : Nat → Nat → Nat → Nat) (l g : Nat) : Nat :=
  gsum (fun b => ind (reachL m R A CW b l g)) k

theorem cnt_succ_le (m k : Nat) (R : Nat → Nat) (A CW : Nat → Nat → Nat → Nat) (l g : Nat) :
    cnt m k R A CW (l + 1) g ≤ gsum (fun b => ind (tchM m (A (l + 1) g) b)) k
      + gsum (fun j => ind (nzM m (CW (l + 1) g j)) * cnt m k R A CW l j) (R l) := by
  have s1 : cnt m k R A CW (l + 1) g ≤ gsum (fun b => ind (tchM m (A (l + 1) g) b)
      + gsum (fun j => ind (nzM m (CW (l + 1) g j) && reachL m R A CW b l j)) (R l)) k :=
    gsum_le _ _ k (fun b _ => Nat.le_trans (ind_or _ _) (Nat.add_le_add_left (ind_any _ (R l)) _))
  refine Nat.le_trans s1 ?_
  rw [gsum_add, gsum_swap (fun b j => ind (nzM m (CW (l + 1) g j) && reachL m R A CW b l j)) (R l) k]
  apply Nat.add_le_add_left
  apply gsum_le _ _ (R l)
  intro j _
  show gsum (fun b => ind (nzM m (CW (l + 1) g j) && reachL m R A CW b l j)) k
    ≤ ind (nzM m (CW (l + 1) g j)) * gsum (fun b => ind (reachL m R A CW b l j)) k
  rw [← gsum_mul]
  apply gsum_le _ _ k
  intro b _
  rw [ind_and2]
  exact Nat.le_of_eq (Nat.mul_comm _ _)

/-- **Layered MOD_m circuits for fkM with top gates reaching at most F blocks.** -/
theorem dep_layers_fkF (m : Nat) (hpos : 0 < m) (n d k F : Nat) (R : Nat → Nat) (A CW H : Nat → Nat → Nat → Nat)
    (T : Nat → Bool) (hC : ∀ x, CL m n d R A CW H T x = fkM m x k)
    (hF : ∀ g, g < R d → cnt m k R A CW d g ≤ F) :
    k * k ≤ k + F * gsum (fun g => cnt m k R A CW d g) (R d) := by
  apply pair_countF k (R d) F (fun g b => reachL m R A CW b d g) _ hF
  intro b c hbk hck hne
  match Nat.lt_or_ge b c with
  | .inl l => exact pair_layers m hpos n d R A CW H T b c (fun y z => (hC _).trans (fk_embM m k b c l hck y z))
  | .inr g =>
    have l : c < b := Nat.lt_of_le_of_ne g (fun e => hne e.symm)
    obtain ⟨g0, hg, h1, h2⟩ := pair_layers m hpos n d R A CW H T c b (fun y z => (hC _).trans (fk_embM m k c b l hbk y z))
    exact ⟨g0, hg, h2, h1⟩

end LibAccPairLayersW

#print axioms LibAccPairLayersW.cnt_succ_le
#print axioms LibAccPairLayersW.dep_layers_fkF
