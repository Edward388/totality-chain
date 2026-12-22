/-
  lib/acc/AccDsLeaves.lean — T46 shared library, P vs NP cell 5' (round 62a, new construction): the direct sum for the
  leaf measure. For a split of the variables into blocks, bl inB F counts the leaves of F reading the block. Fixing
  the variables outside the block to constants (rhoB) leaves a formula with at most bl inB F leaves (lv_restrict),
  and the block leaf counts of disjoint blocks add up to at most the leaves of F (bl_sum). So if every formula for
  the restriction to block i needs Lb i leaves, then
      Σ_{i<m} Lb i ≤ leaves(F)                                                           (ds_leaves)
  with no counting: a direct sum theorem for leaves, valid for oracle formulas of any shape and any oracle.
  Use for D = AND_i g_i (AccLocDiag): leaves(D) ≥ Σ_i L(g_i). Ceiling (ds_ceil, ds_ceil_sq): block bounds ≤ b² give a direct sum ≤ n·b ≤ n², so this stays under W4; beating
  it needs one block function with a bound above b², the original question at block size.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSig3OF

namespace LibAccDsLeaves
open LibAccMagLocal LibAccNechED LibAccW5Sum LibAccMagDnf2

variable (inB : Nat → Bool)

mutual
def bl : OF → Nat
  | .var j => ind (inB j)
  | .neg f => bl f
  | .andG l => blL l
  | .orG l => blL l
  | .modG _ l => blL l
  | .orc l => blL l
def blL : OFL → Nat
  | .nil => 0
  | .cons f l => bl f + blL l
end

def rhoB (z : Nat → Bool) (j : Nat) : Bool ⊕ Nat := cond (inB j) (.inr j) (.inl (z j))

theorem lv_lit_rho (z : Nat → Bool) (j : Nat) : lvO (LibAccSig3OF.litOF (rhoB inB z j)) ≤ ind (inB j) := by
  show lvO (LibAccSig3OF.litOF (cond (inB j) (.inr j) (.inl (z j)))) ≤ ind (inB j)
  cases inB j with
  | true => exact Nat.le_refl 1
  | false => cases z j <;> exact Nat.le_refl 0

mutual
theorem lv_restrict (z : Nat → Bool) : ∀ F : OF, lvO (LibAccSig3OF.subst (rhoB inB z) F) ≤ bl inB F
  | .var j => lv_lit_rho inB z j
  | .neg f => lv_restrict z f
  | .andG l => lv_restrictL z l
  | .orG l => lv_restrictL z l
  | .modG _ l => lv_restrictL z l
  | .orc l => lv_restrictL z l
theorem lv_restrictL (z : Nat → Bool) : ∀ l : OFL, lvOL (LibAccSig3OF.substL (rhoB inB z) l) ≤ blL inB l
  | .nil => Nat.le_refl 0
  | .cons f l => Nat.add_le_add (lv_restrict z f) (lv_restrictL z l)
end

mutual
theorem bl_sum (r m : Nat) : ∀ F : OF, sI (fun i => bl (inBi r i) F) m ≤ lvO F
  | .var j => (one_blk (LibMod.dv r j) m).1
  | .neg f => bl_sum r m f
  | .andG l => blL_sum r m l
  | .orG l => blL_sum r m l
  | .modG _ l => blL_sum r m l
  | .orc l => blL_sum r m l
theorem blL_sum (r m : Nat) : ∀ l : OFL, sI (fun i => blL (inBi r i) l) m ≤ lvOL l
  | .nil => Nat.le_of_eq (sI_zero m)
  | .cons f l => by
    show sI (fun i => bl (inBi r i) f + blL (inBi r i) l) m ≤ lvO f + lvOL l
    rw [sI_add]; exact Nat.add_le_add (bl_sum r m f) (blL_sum r m l)
end

/-- **Direct sum for leaves.** If the restriction of F to block i (outside fixed to z i) needs Lb i leaves, the
    leaves of F are at least Σ Lb i. -/
theorem ds_leaves (r m : Nat) (F : OF) (z : Nat → Nat → Bool) (Lb : Nat → Nat)
    (h : ∀ i, i < m → Lb i ≤ lvO (LibAccSig3OF.subst (rhoB (inBi r i) (z i)) F)) : sI Lb m ≤ lvO F :=
  Nat.le_trans (LibAccGapRedNo.sI_le_lt _ _ m (fun i hi => Nat.le_trans (h i hi) (lv_restrict (inBi r i) (z i) F)))
    (bl_sum r m F)

theorem sI_const (c : Nat) : ∀ m, sI (fun _ => c) m = m * c
  | 0 => (Nat.zero_mul c).symm
  | m + 1 => by
    show sI (fun _ => c) m + c = (m + 1) * c
    rw [sI_const c m, Nat.succ_mul]

/-- **The direct sum stays under the Nechiporuk ceiling.** If each block bound is at most b² (the ceiling for a
    function of b bits, W4 at block scale), the direct sum over m blocks is at most (m·b)·b = n·b ≤ n·n with
    n = m·b: no more than W4. Beating it needs a block function with a lower bound above b², the original question
    at block size. -/
theorem ds_ceil (m b : Nat) (Lb : Nat → Nat) (h : ∀ i, i < m → Lb i ≤ b * b) : sI Lb m ≤ (m * b) * b := by
  have h1 := LibAccGapRedNo.sI_le_lt Lb (fun _ => b * b) m h
  rw [sI_const] at h1
  have e : m * (b * b) = (m * b) * b := by lib_nat
  exact Nat.le_trans h1 (Nat.le_of_eq e)

theorem ds_ceil_sq (m b : Nat) (Lb : Nat → Nat) (h : ∀ i, i < m → Lb i ≤ b * b) (hm : 1 ≤ m) :
    sI Lb m ≤ (m * b) * (m * b) :=
  Nat.le_trans (ds_ceil m b Lb h) (Nat.mul_le_mul_left (m * b) (by
    have := Nat.mul_le_mul_right b hm
    exact Nat.le_trans (Nat.le_of_eq (Nat.one_mul b).symm) this))

end LibAccDsLeaves

#print axioms LibAccDsLeaves.lv_lit_rho
#print axioms LibAccDsLeaves.lv_restrict
#print axioms LibAccDsLeaves.lv_restrictL
#print axioms LibAccDsLeaves.bl_sum
#print axioms LibAccDsLeaves.blL_sum
#print axioms LibAccDsLeaves.ds_leaves
#print axioms LibAccDsLeaves.sI_const
#print axioms LibAccDsLeaves.ds_ceil
#print axioms LibAccDsLeaves.ds_ceil_sq
