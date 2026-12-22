/-
  lib/acc/AccW5Sum.lean — T46 shared library, P vs NP cell 5' (wall W5 of work/PNP_MAG.md, the sum over blocks):
  for an AND of t oracle gates, each over at most ℓ variables, and the m blocks inBi r i (i < m) of a partition of the
  variables, the per-block Nechiporuk exponents of AccW5.w5_and add up to at most ℓ²·t + m.
    gate_blocks   one oracle gate over at most ℓ variables depends on at most ℓ of the blocks
    nDep_sum      Σ_{i<m} nDep (inBi r i) l ≤ ℓ·t
    w5_sum        Σ_{i<m} (ℓ·nDep (inBi r i) l + 1) ≤ ℓ·(ℓ·t) + m
    w5_total      for any function F computed by the AND and any pairwise-separated families Zs i on the blocks, there
                  are exponents d i with |Zs i| ≤ 2^(d i) for i < m and Σ_{i<m} d i ≤ ℓ·(ℓ·t) + m
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccW13

namespace LibAccW5Sum
open Found.Pnp815 LibAccMagLocal LibAccMagNechOracle LibAccNechSep LibAccNechED

def ind (b : Bool) : Nat := cond b 1 0

theorem ind_le (b : Bool) : ind b ≤ 1 := by cases b <;> decide

theorem ind_or (a b : Bool) : ind (a || b) ≤ ind a + ind b := by cases a <;> cases b <;> decide

theorem sI_zero : ∀ m, sI (fun _ => 0) m = 0
  | 0 => rfl
  | m + 1 => by show sI (fun _ => 0) m + 0 = 0; rw [sI_zero m]

theorem sI_mono (f g : Nat → Nat) (h : ∀ i, f i ≤ g i) : ∀ m, sI f m ≤ sI g m
  | 0 => Nat.le_refl 0
  | m + 1 => Nat.add_le_add (sI_mono f g h m) (h m)

theorem sI_mul (c : Nat) (f : Nat → Nat) : ∀ m, sI (fun i => c * f i) m = c * sI f m
  | 0 => by show 0 = c * 0; rw [Nat.mul_zero]
  | m + 1 => by
    show sI (fun i => c * f i) m + c * f m = c * (sI f m + f m)
    rw [sI_mul c f m, Nat.left_distrib]

theorem sI_one : ∀ m, sI (fun _ => 1) m = m
  | 0 => rfl
  | m + 1 => by show sI (fun _ => 1) m + 1 = m + 1; rw [sI_one m]

theorem sI_congr (f g : Nat → Nat) (h : ∀ i, f i = g i) : ∀ m, sI f m = sI g m
  | 0 => rfl
  | m + 1 => by show sI f m + f m = sI g m + g m; rw [sI_congr f g h m, h m]

/-- one variable lies in at most one block. -/
theorem one_blk (d : Nat) : ∀ m, sI (fun i => ind (Nat.beq d i)) m ≤ 1 ∧ (m ≤ d → sI (fun i => ind (Nat.beq d i)) m = 0)
  | 0 => ⟨Nat.zero_le 1, fun _ => rfl⟩
  | m + 1 => by
    have ih := one_blk d m
    show sI (fun i => ind (Nat.beq d i)) m + ind (Nat.beq d m) ≤ 1 ∧
      (m + 1 ≤ d → sI (fun i => ind (Nat.beq d i)) m + ind (Nat.beq d m) = 0)
    cases e : Nat.beq d m with
    | true =>
      have hdm : d = m := Nat.eq_of_beq_eq_true e
      have h0 : sI (fun i => ind (Nat.beq d i)) m = 0 := ih.2 (Nat.le_of_eq hdm.symm)
      refine ⟨?_, fun h => absurd (Nat.lt_of_lt_of_le (Nat.lt_succ_self m) (Nat.le_trans h (Nat.le_of_eq hdm))) (Nat.lt_irrefl m)⟩
      rw [h0]; exact Nat.le_refl 1
    | false =>
      exact ⟨ih.1, fun h => ih.2 (Nat.le_of_succ_le h)⟩

def vOf : OF → Nat
  | .var p => p
  | .neg _ => 0
  | .andG _ => 0
  | .orG _ => 0
  | .modG _ _ => 0
  | .orc _ => 0

def sV (g : Nat → Nat) : OFL → Nat
  | .nil => 0
  | .cons f l => g (vOf f) + sV g l

theorem dep_var (inB : Nat → Bool) (f : OF) (hf : IsVar f) : dep inB f = inB (vOf f) := by
  cases f with
  | var p => rfl
  | neg _ => exact False.elim hf
  | andG _ => exact False.elim hf
  | orG _ => exact False.elim hf
  | modG _ _ => exact False.elim hf
  | orc _ => exact False.elim hf

theorem depL_le (inB : Nat → Bool) : ∀ vs : OFL, VarsOnly vs → ind (depL inB vs) ≤ sV (fun p => ind (inB p)) vs
  | .nil, _ => Nat.le_refl 0
  | .cons f l, h => by
    show ind (dep inB f || depL inB l) ≤ ind (inB (vOf f)) + sV (fun p => ind (inB p)) l
    rw [dep_var inB f h.1]
    exact Nat.le_trans (ind_or _ _) (Nat.add_le_add_left (depL_le inB l h.2) _)

theorem swap (g : Nat → Nat → Nat) (m : Nat) : ∀ vs : OFL,
    sI (fun i => sV (fun p => g i p) vs) m = sV (fun p => sI (fun i => g i p) m) vs
  | .nil => sI_zero m
  | .cons f l => by
    show sI (fun i => g i (vOf f) + sV (fun p => g i p) l) m = sI (fun i => g i (vOf f)) m + sV (fun p => sI (fun i => g i p) m) l
    rw [sI_add, swap g m l]

theorem sV_le (h : Nat → Nat) (hh : ∀ p, h p ≤ 1) : ∀ vs : OFL, sV h vs ≤ lenOL vs
  | .nil => Nat.le_refl 0
  | .cons f l => by
    show h (vOf f) + sV h l ≤ lenOL l + 1
    rw [Nat.add_comm]; exact Nat.add_le_add (sV_le h hh l) (hh _)

/-- **One oracle gate touches at most ℓ blocks.** -/
theorem gate_blocks (r ℓ m : Nat) (f : OF) (hf : OrcOk ℓ f) : sI (fun i => ind (dep (inBi r i) f)) m ≤ ℓ := by
  cases f with
  | var _ => exact False.elim hf
  | neg _ => exact False.elim hf
  | andG _ => exact False.elim hf
  | orG _ => exact False.elim hf
  | modG _ _ => exact False.elim hf
  | orc vs =>
    show sI (fun i => ind (depL (inBi r i) vs)) m ≤ ℓ
    refine Nat.le_trans (sI_mono _ _ (fun i => depL_le (inBi r i) vs hf.1) m) ?_
    rw [swap (fun i p => ind (inBi r i p)) m vs]
    exact Nat.le_trans (sV_le _ (fun p => (one_blk (LibMod.dv r p) m).1) vs) hf.2

theorem nDep_cons (inB : Nat → Bool) (f : OF) (l : OFL) : nDep inB (.cons f l) = ind (dep inB f) + nDep inB l := by
  show (match dep inB f with | true => nDep inB l + 1 | false => nDep inB l) = ind (dep inB f) + nDep inB l
  cases dep inB f with
  | true => show nDep inB l + 1 = 1 + nDep inB l; rw [Nat.add_comm]
  | false => show nDep inB l = 0 + nDep inB l; rw [Nat.zero_add]

/-- **Sum of the dependent gates over the blocks.** -/
theorem nDep_sum (r ℓ m : Nat) : ∀ l : OFL, AndOrc ℓ l → sI (fun i => nDep (inBi r i) l) m ≤ ℓ * lenOL l
  | .nil, _ => by
    show sI (fun _ => 0) m ≤ ℓ * 0
    rw [sI_zero]; exact Nat.zero_le _
  | .cons f l, h => by
    have e : sI (fun i => nDep (inBi r i) (.cons f l)) m = sI (fun i => ind (dep (inBi r i) f) + nDep (inBi r i) l) m := by
      show sI (fun i => nDep (inBi r i) (.cons f l)) m = sI (fun i => ind (dep (inBi r i) f) + nDep (inBi r i) l) m
      exact sI_congr _ _ (fun i => nDep_cons (inBi r i) f l) m
    rw [e, sI_add]
    show _ ≤ ℓ * (lenOL l + 1)
    rw [Nat.left_distrib, Nat.mul_one, Nat.add_comm (ℓ * lenOL l)]
    exact Nat.add_le_add (gate_blocks r ℓ m f h.1) (nDep_sum r ℓ m l h.2)

/-- **W5 summed over the blocks.** -/
theorem w5_sum (r ℓ m : Nat) (l : OFL) (h : AndOrc ℓ l) :
    sI (fun i => ℓ * nDep (inBi r i) l + 1) m ≤ ℓ * (ℓ * lenOL l) + m := by
  rw [sI_add, sI_mul, sI_one]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left ℓ (nDep_sum r ℓ m l h)) m

/-- **W5 for the whole formula.** -/
theorem w5_total (r ℓ m : Nat) (O : List Bool → Bool) (l : OFL) (h : AndOrc ℓ l)
    (F : (Nat → Bool) → Bool) (hF : ∀ x, evO O x (OF.andG l) = F x) (Zs : Nat → List (Nat → Bool))
    (hp : ∀ i, i < m → PW (LibAccW5.SubO (inBi r i) F) (Zs i)) :
    ∃ d : Nat → Nat, (∀ i, i < m → (Zs i).length ≤ 2 ^ d i) ∧ sI d m ≤ ℓ * (ℓ * lenOL l) + m :=
  ⟨fun i => ℓ * nDep (inBi r i) l + 1,
   fun i hi => LibAccW5.w5_and (inBi r i) O ℓ l h F hF (Zs i) (hp i hi),
   w5_sum r ℓ m l h⟩

end LibAccW5Sum

#print axioms LibAccW5Sum.ind_le
#print axioms LibAccW5Sum.ind_or
#print axioms LibAccW5Sum.sI_zero
#print axioms LibAccW5Sum.sI_mono
#print axioms LibAccW5Sum.sI_mul
#print axioms LibAccW5Sum.sI_one
#print axioms LibAccW5Sum.sI_congr
#print axioms LibAccW5Sum.one_blk
#print axioms LibAccW5Sum.dep_var
#print axioms LibAccW5Sum.depL_le
#print axioms LibAccW5Sum.swap
#print axioms LibAccW5Sum.sV_le
#print axioms LibAccW5Sum.gate_blocks
#print axioms LibAccW5Sum.nDep_cons
#print axioms LibAccW5Sum.nDep_sum
#print axioms LibAccW5Sum.w5_sum
#print axioms LibAccW5Sum.w5_total
