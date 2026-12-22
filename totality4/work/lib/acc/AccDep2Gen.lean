import lib.acc.AccDep2Sub
import lib.acc.AccFormCeil
/-
  lib/acc/AccDep2Gen.lean — T46 shared library, P vs NP cell 5' (round 376, wall W60: abstract depth-2 layers).
  gen_sep: a layer of r arbitrary gates on k inputs, each either a function of one input form mod 6 (gates in S) or
  a function of a single input y_J (other gates), under a top MOD_6 gate with any output map, does not compute MOD_5
  once 4 L ≤ k and 6^L 6^(|S|+1) < 7^L — a single-input gate is a MOD_6 gate reading the unit form e_J
  (reduction to AccDep2Sep.dep2_sep). sw_mix: on inputs mixing a fixed base (outside P) with a free vector on P, a
  form splits into a constant and a form of the free vector — the base-point version of AccDep2Sub.sw_emb.
    gval_unit, gen_sep, cond_split, sw_mix0, sw_mix
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccDep2Gen
open LibMod
open LibAccMod2Affine (sw)
open LibAccDep2Sep (gsum gsum_congr cntS selF gval Sep dep2_sep)
open LibAccDep2Sub (emb sw_emb)
open LibAccFormCeil (unit sw_unit)

theorem gval_unit (k : Nat) (y : Nat → Bool) (J u v : Nat) (hJ : J < k) :
    (fun z => cond (Nat.beq z 0) v u) (md 6 (sw (unit J) y k)) = cond (y J) u v := by
  show cond (Nat.beq (md 6 (sw (unit J) y k)) 0) v u = cond (y J) u v
  rw [sw_unit y J k hJ]
  cases y J
  · rfl
  · rfl

/-- **Abstract depth-2 separation.** -/
theorem gen_sep (k r : Nat) (S : Nat → Bool) (A hS : Nat → Nat → Nat) (J u v : Nat → Nat)
    (G : Nat → (Nat → Bool) → Nat) (T : Nat → Bool) (L : Nat)
    (hG : ∀ i, i < r → ∀ y, G i y = cond (S i) (hS i (md 6 (sw (A i) y k))) (cond (y (J i)) (u i) (v i)))
    (hJ : ∀ i, i < r → S i = false → J i < k)
    (hL : 6 ^ L * 6 ^ (cntS S r + 1) < 7 ^ L) (hn : L * 4 ≤ k)
    (hc : ∀ y, T (md 6 (gsum (fun i => G i y) r)) = Nat.beq (md 5 (sw (fun _ => 1) y k)) 0) : False := by
  let a : Nat → Nat → Nat := fun i => cond (S i) (A i) (unit (J i))
  let h : Nat → Nat → Nat := fun i => cond (S i) (hS i) (fun z => cond (Nat.beq z 0) (v i) (u i))
  apply dep2_sep S k a h J r T L _ hL hn
  · intro y
    have e : gsum (gval k a h y) r = gsum (fun i => G i y) r := by
      apply gsum_congr
      intro i hi
      rw [hG i hi y]
      show h i (md 6 (sw (a i) y k)) = _
      cases hs : S i
      · show cond (S i) (hS i) (fun z => cond (Nat.beq z 0) (v i) (u i)) (md 6 (sw (cond (S i) (A i) (unit (J i))) y k)) = _
        rw [hs]
        exact gval_unit k y (J i) (u i) (v i) (hJ i hi hs)
      · show cond (S i) (hS i) (fun z => cond (Nat.beq z 0) (v i) (u i)) (md 6 (sw (cond (S i) (A i) (unit (J i))) y k)) = _
        rw [hs]; rfl
    rw [e]
    exact hc y
  · intro i hi hs
    refine ⟨hJ i hi hs, ?_⟩
    intro t _ hne
    show md 6 (cond (S i) (A i) (unit (J i)) t) = 0
    rw [hs]
    show md 6 (cond (Nat.beq t (J i)) 1 0) = 0
    rw [LibAccMod2Affine.beq_ne hne]
    rfl

/-- inputs: free vector y on P (in order), fixed base elsewhere. -/
def mixF (P base y : Nat → Bool) : Nat → Bool := fun j => cond (P j) (y (cntS P j)) (base j)

theorem cond_split (p b c : Bool) (w : Nat) :
    cond (cond p c b) w 0 = cond b (cond p 0 w) 0 + cond (p && c) w 0 := by
  cases p <;> cases b <;> cases c <;> first | rfl | exact (Nat.zero_add w).symm

theorem sw_mix0 (P base y : Nat → Bool) (a : Nat → Nat) : ∀ n,
    sw a (mixF P base y) n = sw (fun j => cond (P j) 0 (a j)) base n + sw a (emb P y) n
  | 0 => rfl
  | n + 1 => by
    show sw a (mixF P base y) n + cond (cond (P n) (y (cntS P n)) (base n)) (a n) 0
      = sw (fun j => cond (P j) 0 (a j)) base n + cond (base n) (cond (P n) 0 (a n)) 0
        + (sw a (emb P y) n + cond (P n && y (cntS P n)) (a n) 0)
    rw [sw_mix0 P base y a n, cond_split]
    generalize sw (fun j => cond (P j) 0 (a j)) base n = B
    generalize sw a (emb P y) n = E
    generalize cond (base n) (cond (P n) 0 (a n)) 0 = c1
    generalize cond (P n && y (cntS P n)) (a n) 0 = c2
    lib_nat

/-- **Base-point splitting of a form.** -/
theorem sw_mix (P base y : Nat → Bool) (a : Nat → Nat) (n : Nat) :
    sw a (mixF P base y) n = sw (fun j => cond (P j) 0 (a j)) base n + sw (fun t => a (selF P n t)) y (cntS P n) := by
  rw [sw_mix0, sw_emb]

end LibAccDep2Gen

#print axioms LibAccDep2Gen.gval_unit
#print axioms LibAccDep2Gen.gen_sep
#print axioms LibAccDep2Gen.cond_split
#print axioms LibAccDep2Gen.sw_mix0
#print axioms LibAccDep2Gen.sw_mix
