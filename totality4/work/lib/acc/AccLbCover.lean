/-
  lib/acc/AccLbCover.lean — T46 shared library, P vs NP cell 5' (round 87): the direct sum for overlapping blocks
  (round 85 in Lean). Blocks are any family of variable sets B i (i < m); if every variable lies in at most c of
  them (cover bound), the block leaf counts add up to at most c times the leaves (bl_cover). So if fixing the
  variables outside B i turns P into Q i and every formula for Q i needs Lb i leaves, then for every formula G of P,
  Σ_{i<m} Lb i ≤ c·leaves(G) (lb_cover). With N blocks of size b over n variables, c = N·b/n, which cancels the
  gain from more blocks: the overlapping version gives the same n·X/b as disjoint blocks (W4).
    bl_cover, lb_cover
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccLbBlocks

namespace LibAccLbCover
open LibAccMagLocal LibAccMagDnf2 LibAccKrwCond LibAccSig3OF LibAccBinCnf LibAccDsLeaves LibAccNechED LibAccW5Sum

theorem mul_add' (c a b : Nat) : c * (a + b) = c * a + c * b := by lib_nat

mutual
theorem bl_cover (B : Nat → Nat → Bool) (m c : Nat) (hc : ∀ j, sI (fun i => bl (B i) (.var j)) m ≤ c) :
    ∀ F : OF, sI (fun i => bl (B i) F) m ≤ c * lvO F
  | .var j => Nat.le_trans (hc j) (Nat.le_of_eq (Nat.mul_one c).symm)
  | .neg f => bl_cover B m c hc f
  | .andG l => blL_cover B m c hc l
  | .orG l => blL_cover B m c hc l
  | .modG _ l => blL_cover B m c hc l
  | .orc l => blL_cover B m c hc l
theorem blL_cover (B : Nat → Nat → Bool) (m c : Nat) (hc : ∀ j, sI (fun i => bl (B i) (.var j)) m ≤ c) :
    ∀ l : OFL, sI (fun i => blL (B i) l) m ≤ c * lvOL l
  | .nil => Nat.le_trans (Nat.le_of_eq (sI_zero m)) (Nat.zero_le _)
  | .cons f l => by
    show sI (fun i => bl (B i) f + blL (B i) l) m ≤ c * (lvO f + lvOL l)
    rw [sI_add, mul_add']
    exact Nat.add_le_add (bl_cover B m c hc f) (blL_cover B m c hc l)
end

/-- **Overlapping direct sum.** -/
theorem lb_cover (O : List Bool → Bool) (P : (Nat → Bool) → Bool) (Q : Nat → (Nat → Bool) → Bool)
    (B : Nat → Nat → Bool) (m c : Nat) (hc : ∀ j, sI (fun i => bl (B i) (.var j)) m ≤ c)
    (z : Nat → Nat → Bool) (Lb : Nat → Nat)
    (hρ : ∀ i x, i < m → P (fun j => fillB x (rhoB (B i) (z i) j)) = Q i x)
    (h : ∀ i, i < m → LB O (Q i) (Lb i)) (G : OF) (hG : ∀ x, evO O x G = P x) : sI Lb m ≤ c * lvO G :=
  Nat.le_trans
    (LibAccGapRedNo.sI_le_lt _ _ m (fun i hi => Nat.le_trans
      (h i hi (subst (rhoB (B i) (z i)) G) (fun x => by
        rw [ev_subst O _ x G, hG]
        exact hρ i x hi))
      (lv_restrict (B i) (z i) G)))
    (bl_cover B m c hc G)

end LibAccLbCover

#print axioms LibAccLbCover.mul_add'
#print axioms LibAccLbCover.bl_cover
#print axioms LibAccLbCover.blL_cover
#print axioms LibAccLbCover.lb_cover
