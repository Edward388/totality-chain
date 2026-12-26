/-
  lib/acc/AccDepthSub.lean — T46 shared library, P vs NP cell 5' (round 1433, for window 5's s5_of_krwD): depth of
  a formula after substitution and after embedding into oracle formulas.
    dp_emb, dpL_emb     dpO (emb f) = dpA f (embedding an AC/ACC formula keeps its depth)
    dp_sub, dpL_sub     if every substituted formula has depth <= c then dpA (substA s f) <= dpA f + c
    dp_cst              constants (empty AND / empty OR) have depth 1
    dp_emb_sub          dpO (emb (substA s f)) <= dpA f + c, the form used in s5_of_krw (restr1)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMagDeg
import lib.acc.AccCompose
import lib.acc.AccEwAF4

namespace LibAccDepthSub
open Found.Pnp815 LibAccMagLocal LibAccMagDeg LibAccCompose

mutual
theorem dp_emb : ∀ f : AF, dpO (emb f) = dpA f
  | .var _ => rfl
  | .neg f => dp_emb f
  | .andG l => by show dpOL (embL l) + 1 = dpL l + 1; rw [dpL_emb l]
  | .orG l => by show dpOL (embL l) + 1 = dpL l + 1; rw [dpL_emb l]
  | .modG _ l => by show dpOL (embL l) + 1 = dpL l + 1; rw [dpL_emb l]
theorem dpL_emb : ∀ l : AFL, dpOL (embL l) = dpL l
  | .nil => rfl
  | .cons f l => by
    show Nat.max (dpO (emb f)) (dpOL (embL l)) = Nat.max (dpA f) (dpL l)
    rw [dp_emb f, dpL_emb l]
end

theorem succ_c (a c : Nat) : a + c + 1 = a + 1 + c := by lib_nat

mutual
theorem dp_sub (s : Nat → AF) (c : Nat) (h : ∀ i, dpA (s i) ≤ c) : ∀ f : AF, dpA (substA s f) ≤ dpA f + c
  | .var i => by show dpA (s i) ≤ 0 + c; rw [Nat.zero_add]; exact h i
  | .neg f => dp_sub s c h f
  | .andG l => by
    show dpL (substL s l) + 1 ≤ dpL l + 1 + c
    rw [← succ_c]; exact Nat.succ_le_succ (dpL_sub s c h l)
  | .orG l => by
    show dpL (substL s l) + 1 ≤ dpL l + 1 + c
    rw [← succ_c]; exact Nat.succ_le_succ (dpL_sub s c h l)
  | .modG _ l => by
    show dpL (substL s l) + 1 ≤ dpL l + 1 + c
    rw [← succ_c]; exact Nat.succ_le_succ (dpL_sub s c h l)
theorem dpL_sub (s : Nat → AF) (c : Nat) (h : ∀ i, dpA (s i) ≤ c) : ∀ l : AFL, dpL (substL s l) ≤ dpL l + c
  | .nil => Nat.zero_le _
  | .cons f l => by
    show Nat.max (dpA (substA s f)) (dpL (substL s l)) ≤ Nat.max (dpA f) (dpL l) + c
    exact LibAccEwAF4.max_le _ _ _
      (Nat.le_trans (dp_sub s c h f) (Nat.add_le_add_right (LibAccToLC.max_le_l _ _) c))
      (Nat.le_trans (dpL_sub s c h l) (Nat.add_le_add_right (LibAccToLC.max_le_r _ _) c))
end

theorem dp_cst_t : dpA (.andG .nil) = 1 := rfl
theorem dp_cst_f : dpA (.orG .nil) = 1 := rfl

/-- the form used in s5_of_krw: embed after substituting formulas of depth <= c. -/
theorem dp_emb_sub (s : Nat → AF) (c : Nat) (h : ∀ i, dpA (s i) ≤ c) (f : AF) :
    dpO (emb (substA s f)) ≤ dpA f + c := by
  rw [dp_emb]; exact dp_sub s c h f

end LibAccDepthSub

#print axioms LibAccDepthSub.dp_emb
#print axioms LibAccDepthSub.dpL_emb
#print axioms LibAccDepthSub.succ_c
#print axioms LibAccDepthSub.dp_sub
#print axioms LibAccDepthSub.dpL_sub
#print axioms LibAccDepthSub.dp_cst_t
#print axioms LibAccDepthSub.dp_cst_f
#print axioms LibAccDepthSub.dp_emb_sub
