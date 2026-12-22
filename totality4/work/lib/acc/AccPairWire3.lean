/-
  lib/acc/AccPairWire3.lean — T46 shared library, P vs NP cell 5' (round 488, depth 3 in path cost). The number of
  blocks a middle gate reaches is at most the sum, over the bottom gates feeding it with a nonzero weight mod 6, of
  their fan-in (reach_le). Hence every depth-3 MOD_6 circuit C3 computing AccPairFk.fk in which every middle gate
  reaches at most F blocks has k*k <= k + F*P, P = sum over middle gates g and bottom gates j -> g of fan-in(j)
  (the number of input-to-middle paths, dep3_fkP).
    ind_and2, reach_le, dep3_fkP
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccPairWire
namespace LibAccPairWire3
set_option autoImplicit false
open LibMod
open LibAccDep2Sep (gsum gsum_congr)
open LibAccHashSum (gsum_swap)
open LibAccHashCnt (ind)
open LibAccHashAvg (gsum_le gsum_mul)
open LibAccPairTouch (tch)
open LibAccPairTouch3 (C3 nz reach)
open LibAccPairCount (pair_countF)
open LibAccPairWire (fanin ind_any tch_le_fanin)
open LibAccPairFk (fk fk_emb)

theorem ind_and2 (p q : Bool) : ind (p && q) = ind q * ind p := by
  cases p <;> cases q <;> rfl

theorem reach_le (r k : Nat) (a cw : Nat → Nat → Nat) (g : Nat) :
    gsum (fun b => ind (reach r a cw g b)) k ≤ gsum (fun j => ind (nz (cw g j)) * fanin (a j) (6 * k)) r := by
  have s1 : gsum (fun b => ind (reach r a cw g b)) k ≤
      gsum (fun b => gsum (fun j => ind (tch (a j) b && nz (cw g j))) r) k :=
    gsum_le _ _ k (fun b _ => ind_any _ r)
  rw [gsum_swap (fun b j => ind (tch (a j) b && nz (cw g j))) r k] at s1
  refine Nat.le_trans s1 (gsum_le _ _ r (fun j _ => ?_))
  have e : gsum (fun b => ind (tch (a j) b && nz (cw g j))) k = ind (nz (cw g j)) * gsum (fun b => ind (tch (a j) b)) k := by
    rw [← gsum_mul]
    apply gsum_congr
    intro b _
    exact ind_and2 _ _
  rw [e]
  exact Nat.mul_le_mul_left _ (tch_le_fanin (a j) k)

/-- **Depth-3 MOD_6 circuits for fk, in input-to-middle paths.** -/
theorem dep3_fkP (n r q k F : Nat) (a hb cw hm : Nat → Nat → Nat) (T : Nat → Bool)
    (hC : ∀ x, C3 n r q a hb cw hm T x = fk x k)
    (hF : ∀ g, g < q → gsum (fun b => ind (reach r a cw g b)) k ≤ F) :
    k * k ≤ k + F * gsum (fun g => gsum (fun j => ind (nz (cw g j)) * fanin (a j) (6 * k)) r) q := by
  have p := pair_countF k q F (fun g b => reach r a cw g b) (fun b c hbk hck hne => by
    match Nat.lt_or_ge b c with
    | .inl l => exact LibAccPairTouch3.pair_touch3 n r q a hb cw hm T b c (fun y z => (hC _).trans (fk_emb k b c l hck y z))
    | .inr g =>
      have l : c < b := Nat.lt_of_le_of_ne g (fun e => hne e.symm)
      obtain ⟨g0, hg, h1, h2⟩ := LibAccPairTouch3.pair_touch3 n r q a hb cw hm T c b
        (fun y z => (hC _).trans (fk_emb k c b l hbk y z))
      exact ⟨g0, hg, h2, h1⟩) hF
  exact Nat.le_trans p (Nat.add_le_add_left (Nat.mul_le_mul_left F (gsum_le _ _ q (fun g _ => reach_le r k a cw g))) k)

end LibAccPairWire3

#print axioms LibAccPairWire3.ind_and2
#print axioms LibAccPairWire3.reach_le
#print axioms LibAccPairWire3.dep3_fkP
