/-
  lib/acc/AccPairAndW.lean — T46 shared library, P vs NP cell 5' (round 500, path form for MOD_m o AND). The number of
  blocks a middle gate reaches is at most the sum over its nonzero-weight ANDs of the blocks each AND touches
  (reachA_le); with every middle gate reaching at most F blocks, k*k <= k + F * sum over (gate, AND) wires of the
  blocks the AND touches (dep2_and_fkP).
    reachA_le, dep2_and_fkP
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccPairAnd
namespace LibAccPairAndW
set_option autoImplicit false
open LibMod
open LibAccDep2Sep (gsum gsum_congr)
open LibAccHashSum (gsum_swap)
open LibAccHashCnt (ind)
open LibAccHashAvg (gsum_le gsum_mul)
open LibAccPairCount (pair_countF)
open LibAccPairWire (ind_any)
open LibAccPairWire3 (ind_and2)
open LibAccPairModM (fkM fk_embM)
open LibAccPairModM3 (nzM)
open LibAccPairAnd (touchA reachA C2A pair_and)

theorem reachA_le (m n U k : Nat) (S : Nat → Nat → Bool) (a : Nat → Nat → Nat) (g : Nat) :
    gsum (fun b => ind (reachA m n U S a g b)) k
      ≤ gsum (fun u => ind (nzM m (a g u)) * gsum (fun b => ind (touchA m n (S u) b)) k) U := by
  have s1 : gsum (fun b => ind (reachA m n U S a g b)) k ≤
      gsum (fun b => gsum (fun u => ind (nzM m (a g u) && touchA m n (S u) b)) U) k :=
    gsum_le _ _ k (fun b _ => ind_any _ U)
  rw [gsum_swap (fun b u => ind (nzM m (a g u) && touchA m n (S u) b)) U k] at s1
  refine Nat.le_trans s1 (Nat.le_of_eq ?_)
  apply gsum_congr
  intro u _
  rw [← gsum_mul]
  apply gsum_congr
  intro b _
  exact (ind_and2 _ _).trans (Nat.mul_comm _ _)

/-- **MOD_m o AND for fkM, in gate-to-AND wires weighted by AND block spread.** -/
theorem dep2_and_fkP (m : Nat) (hpos : 0 < m) (n U r k F : Nat) (S : Nat → Nat → Bool) (a h : Nat → Nat → Nat)
    (T : Nat → Bool) (hC : ∀ x, C2A m n U r S a h T x = fkM m x k)
    (hF : ∀ g, g < r → gsum (fun b => ind (reachA m n U S a g b)) k ≤ F) :
    k * k ≤ k + F * gsum (fun g => gsum (fun u => ind (nzM m (a g u)) * gsum (fun b => ind (touchA m n (S u) b)) k) U) r := by
  have p := pair_countF k r F (fun g b => reachA m n U S a g b) (fun b c hbk hck hne => by
    match Nat.lt_or_ge b c with
    | .inl l => exact pair_and m hpos n U r S a h T b c (fun y z => (hC _).trans (fk_embM m k b c l hck y z))
    | .inr g =>
      have l : c < b := Nat.lt_of_le_of_ne g (fun e => hne e.symm)
      obtain ⟨g0, hg, h1, h2⟩ := pair_and m hpos n U r S a h T c b (fun y z => (hC _).trans (fk_embM m k c b l hbk y z))
      exact ⟨g0, hg, h2, h1⟩) hF
  exact Nat.le_trans p (Nat.add_le_add_left (Nat.mul_le_mul_left F (gsum_le _ _ r (fun g _ => reachA_le m n U k S a g))) k)

end LibAccPairAndW

#print axioms LibAccPairAndW.reachA_le
#print axioms LibAccPairAndW.dep2_and_fkP
