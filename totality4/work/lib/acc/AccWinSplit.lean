/-
  lib/acc/AccWinSplit.lean — T46 shared library, P vs NP cell 5' (round 1305, unit route for W66, all windows).
  w66_split: for a depth-2 MOD_6 circuit computing the second count bit (as in AccUnitW66.w66_units) and an injective
  placement of m blocks of 2k+1 windows of S inputs, either the unit bound holds (some duplicate-free list ps of
  inputs below n with m (t+1) <= sumDeg G ps + 11 (t D + 2)(t + 1) for all t), or some window is parity-forced: a
  mod-2 combination c of the large gates reads every position of that window with odd weight.
  Each window is decided by AccWinAlt.win_alt; the blocks are chosen by finite choice (fin_choiceT), no axiom.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccWinAlt
import lib.acc.AccUnitW66
namespace LibAccWinSplit
open LibMod (md)
open LibAccCoverB (sumN)
open LibAccSqAdd (wAt)
open LibAccXm6W (cntGW)
open LibAccB2Walsh (cntB)
open LibAccFull1Chk (b2t)
open LibAccUnitW (Nodup LtL)
open LibAccUnitMk (Inj)
open LibAccUnitBlk (nthW)
open LibAccIndepGreedy (FanL sumDeg)
open LibAccF2Alt (xs)
open LibAccWinAlt (od win_alt)

theorem fin_choiceT {α : Type} (d : α) (Q : Nat → α → Prop) :
    ∀ m : Nat, (∀ j, j < m → ∃ a, Q j a) → ∃ F : Nat → α, ∀ j, j < m → Q j (F j)
  | 0, _ => ⟨fun _ => d, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | m + 1, h => by
    obtain ⟨F, hF⟩ := fin_choiceT d Q m (fun j hj => h j (Nat.lt_succ_of_lt hj))
    obtain ⟨a, ha⟩ := h m (Nat.lt_succ_self m)
    refine ⟨fun j => cond (Nat.beq j m) a (F j), fun j hj => ?_⟩
    show Q j (cond (Nat.beq j m) a (F j))
    cases e : Nat.beq j m
    · cases Nat.lt_or_ge j m with
      | inl q => exact hF j q
      | inr q =>
        have : j = m := Nat.le_antisymm (Nat.le_of_lt_succ hj) q
        rw [this, LibAccF2Alt.beq_self] at e; exact Bool.noConfusion e
    · rw [Nat.eq_of_beq_eq_true e]; exact ha

theorem all_or_ex (P R : Nat → Prop) : ∀ m : Nat, (∀ j, j < m → P j ∨ R j) → (∀ j, j < m → P j) ∨ ∃ j, j < m ∧ R j
  | 0, _ => Or.inl (fun _ h => absurd h (Nat.not_lt_zero _))
  | m + 1, h => by
    cases all_or_ex P R m (fun j hj => h j (Nat.lt_succ_of_lt hj)) with
    | inr q => obtain ⟨j, hj, r⟩ := q; exact Or.inr ⟨j, Nat.lt_succ_of_lt hj, r⟩
    | inl q =>
      cases h m (Nat.lt_succ_self m) with
      | inr r => exact Or.inr ⟨m, Nat.lt_succ_self m, r⟩
      | inl pm => exact Or.inl (fun j hj => by
          cases Nat.lt_or_ge j m with
          | inl a => exact q j a
          | inr a => rw [Nat.le_antisymm (Nat.le_of_lt_succ hj) a]; exact pm)

def cl (x : Nat) : Nat := cond (Nat.beq x 1) 1 0

theorem cl_le (x : Nat) : cl x ≤ 1 := by unfold cl; cases Nat.beq x 1; exact Nat.zero_le 1; exact Nat.le_refl 1

theorem cl_eq (x : Nat) (h : x ≤ 1) : cl x = x := by
  unfold cl
  match x, h with
  | 0, _ => rfl
  | 1, _ => rfl
  | x + 2, h => exact absurd h (Nat.not_succ_le_zero _ ∘ Nat.le_of_succ_le_succ)

theorem sumN_congr (f g : Nat → Nat) (h : ∀ p, f p = g p) : ∀ S : Nat, sumN f S = sumN g S
  | 0 => rfl
  | S + 1 => by show sumN f S + f S = sumN g S + g S; rw [sumN_congr f g h S, h S]

/-- **w66_split.** -/
theorem w66_split (n : Nat) (L G : List (List Nat × Nat)) (psi : Nat → Bool)
    (hc : ∀ x : List Bool, x.length = n → psi (md 6 (cntGW L x + cntGW G x)) = b2t (cntB x))
    (x : List Bool) (hx : x.length = n) (D : Nat) (hfan : ∀ l : List Nat, Nodup l → FanL D l G)
    (S m : Nat) (pos : Nat → Nat)
    (hinj : Inj pos (S * (2 * L.length + 1) * m)) (hn : ∀ i, pos i < n) :
    (∃ ps : List Nat, Nodup ps ∧ LtL n ps ∧ ∀ t : Nat, m * (t + 1) ≤ sumDeg G ps + 11 * (t * D + 2) * (t + 1)) ∨
    (∃ j C, j < m ∧ C < 2 * L.length + 1 ∧ ∃ c : Nat → Bool, ∀ p, p < S →
      xs (fun t => c t && od (wAt (nthW L t) (pos (S * (2 * L.length + 1) * j + (S * C + p))))) L.length = true) := by
  let W := 2 * L.length + 1
  let idx : Nat → Nat → Nat → Nat := fun j C p => pos (S * W * j + (S * C + p))
  let Blk : Nat → Nat → (Nat → Nat) → Prop := fun j C bk => (∀ p, bk p ≤ 1) ∧
      (∀ t, t < L.length → md 2 (sumN (fun p => bk p * wAt (nthW L t) (idx j C p)) S) = 0) ∧ md 2 (sumN bk S) = 1
  let Frc : Nat → Nat → Prop := fun j C => ∃ c : Nat → Bool, ∀ p, p < S →
      xs (fun t => c t && od (wAt (nthW L t) (idx j C p))) L.length = true
  have hw : ∀ j, j < m → (∀ C, C < W → ∃ bk, Blk j C bk) ∨ ∃ C, C < W ∧ Frc j C := fun j _ =>
    all_or_ex (fun C => ∃ bk, Blk j C bk) (Frc j) W (fun C _ => win_alt L S (idx j C))
  cases all_or_ex (fun j => ∀ C, C < W → ∃ bk, Blk j C bk) (fun j => ∃ C, C < W ∧ Frc j C) m hw with
  | inr h =>
    obtain ⟨j, hj, C, hC, hf⟩ := h
    exact Or.inr ⟨j, C, hj, hC, hf⟩
  | inl h =>
    have hF : ∀ j, j < m → ∃ F : Nat → Nat → Nat, ∀ C, C < W → Blk j C (F C) := fun j hj =>
      fin_choiceT (fun _ => 0) (Blk j) W (h j hj)
    obtain ⟨B, hB⟩ := fin_choiceT (fun _ _ => 0) (fun j F => ∀ C, C < W → Blk j C (F C)) m hF
    let bk : Nat → Nat → Nat → Nat := fun j C p => cl (B j C p)
    have eq : ∀ j C, j < m → C < W → ∀ p, bk j C p = B j C p := fun j C hj hC p => cl_eq _ ((hB j hj C hC).1 p)
    refine Or.inl (LibAccUnitW66.w66_units n L G psi hc x hx D hfan S m pos hinj hn bk (fun j C p => cl_le _)
      (fun j C t hj hC ht => ?_) (fun j C hj hC => ?_))
    · rw [sumN_congr _ (fun p => B j C p * wAt (nthW L t) (idx j C p)) (fun p => by rw [eq j C hj hC p]) S]
      exact (hB j hj C hC).2.1 t ht
    · rw [sumN_congr _ (B j C) (fun p => eq j C hj hC p) S]
      exact (hB j hj C hC).2.2

end LibAccWinSplit

#print axioms LibAccWinSplit.fin_choiceT
#print axioms LibAccWinSplit.all_or_ex
#print axioms LibAccWinSplit.cl_le
#print axioms LibAccWinSplit.cl_eq
#print axioms LibAccWinSplit.sumN_congr
#print axioms LibAccWinSplit.w66_split
