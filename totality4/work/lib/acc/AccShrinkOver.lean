/-
  lib/acc/AccShrinkOver.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), 5' round 120: overlapping
  restrictions. If b substitutions keep every variable in at most m of them, the restricted leaf counts sum to at
  most m times the leaves (lv_sumM), and the restriction with the fewest leaves gives b·L(F k) ≤ m·L(F (k+1))
  (shrink_over). A shrinkage factor above the variable growth needs a family with b/m above it that still turns
  formulas for F (k+1) into formulas for F k.
    lv_sumM, lv_sumML, shrink_over
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccShrinkAvg

namespace LibAccShrinkOver
open LibAccMagLocal LibAccMagDnf2 LibAccSig3OF LibAccKrwAvg LibAccShrinkAvg

mutual
theorem lv_sumM (ρ : Nat → Nat → Bool ⊕ Nat) (b m : Nat) (hρ : ∀ i, sumB (fun j => lvO (litOF (ρ j i))) b ≤ m) :
    ∀ g : OF, sumB (fun j => lvO (subst (ρ j) g)) b ≤ m * lvO g
  | .var i => Nat.le_trans (hρ i) (Nat.le_of_eq (Nat.mul_one m).symm)
  | .neg f => lv_sumM ρ b m hρ f
  | .andG l => lv_sumML ρ b m hρ l
  | .orG l => lv_sumML ρ b m hρ l
  | .modG _ l => lv_sumML ρ b m hρ l
  | .orc l => lv_sumML ρ b m hρ l
theorem lv_sumML (ρ : Nat → Nat → Bool ⊕ Nat) (b m : Nat) (hρ : ∀ i, sumB (fun j => lvO (litOF (ρ j i))) b ≤ m) :
    ∀ l : OFL, sumB (fun j => lvOL (substL (ρ j) l)) b ≤ m * lvOL l
  | .nil => by
    show sumB (fun _ => 0) b ≤ m * 0
    induction b with
    | zero => exact Nat.zero_le _
    | succ b ih => exact ih (fun i => Nat.le_trans (Nat.le_add_right _ _) (hρ i))
  | .cons f l => by
    show sumB (fun j => lvO (subst (ρ j) f) + lvOL (substL (ρ j) l)) b ≤ m * (lvO f + lvOL l)
    rw [sumB_add]
    have e : m * (lvO f + lvOL l) = m * lvO f + m * lvOL l := by
      generalize lvO f = p
      generalize lvOL l = q
      lib_nat
    rw [e]
    exact Nat.add_le_add (lv_sumM ρ b m hρ f) (lv_sumML ρ b m hρ l)
end

/-- **Overlapping restrictions.** -/
theorem shrink_over (O : List Bool → Bool) (F : Nat → (Nat → Bool) → Bool) (c m : Nat)
    (ρ : Nat → Nat → Bool ⊕ Nat) (hρ : ∀ i, sumB (fun j => lvO (litOF (ρ j i))) (c + 1) ≤ m)
    (hF : ∀ k (G : OF), (∀ x, evO O x G = F (k + 1) x) → ∀ j, j < c + 1 → ∀ x, evO O x (subst (ρ j) G) = F k x)
    (k : Nat) (G : OF) (hG : ∀ x, evO O x G = F (k + 1) x) :
    ∃ G' : OF, (∀ x, evO O x G' = F k x) ∧ (c + 1) * lvO G' ≤ m * lvO G :=
  match exists_min (fun j => lvO (subst (ρ j) G)) c with
  | ⟨j, hj, hm⟩ => ⟨subst (ρ j) G, hF k G hG j hj,
      Nat.le_trans (Nat.le_of_eq (Nat.mul_comm _ _))
        (Nat.le_trans (sumB_ge _ _ (c + 1) hm) (lv_sumM ρ (c + 1) m hρ G))⟩

end LibAccShrinkOver

#print axioms LibAccShrinkOver.lv_sumM
#print axioms LibAccShrinkOver.lv_sumML
#print axioms LibAccShrinkOver.shrink_over
