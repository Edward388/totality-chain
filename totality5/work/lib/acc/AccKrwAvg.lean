/-
  lib/acc/AccKrwAvg.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), 5' round 110 (route S-e of round 108):
  the exact averaging step of the composition route. For b substitutions ρ 0 … ρ (b−1) in which every variable is
  kept (sent to a variable) by at most one of them — constants cost no leaves in the OF model —
      Σ_j lvO (subst (ρ j) G) ≤ lvO G                                                             (lv_sum)
  so if every restricted formula still needs X leaves, then G has at least X·b leaves (avg_lb). With ρ j keeping
  position j of every AND_b block and setting the others to 1 this is L(f∘AND_b) ≥ b·L(f), MOD gates included;
  the factor b equals the growth of the number of variables, so the exponent stays 1 (round 109, wall W27).
    sumB, sumB_add, sumB_ge, lv_sum, lv_sumL, avg_lb
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccKrwShrink
import lib.acc.AccSig3OF

namespace LibAccKrwAvg
open LibAccMagLocal LibAccMagDnf2 LibAccSig3OF

def sumB (a : Nat → Nat) : Nat → Nat
  | 0 => 0
  | b + 1 => sumB a b + a b

theorem sumB_add (a c : Nat → Nat) : ∀ b, sumB (fun j => a j + c j) b = sumB a b + sumB c b
  | 0 => rfl
  | b + 1 => by
    show sumB (fun j => a j + c j) b + (a b + c b) = sumB a b + a b + (sumB c b + c b)
    rw [sumB_add a c b]
    generalize sumB a b = p
    generalize sumB c b = q
    generalize a b = u
    generalize c b = v
    lib_nat

theorem sumB_ge (a : Nat → Nat) (X : Nat) : ∀ b, (∀ j, j < b → X ≤ a j) → X * b ≤ sumB a b
  | 0, _ => Nat.le_refl 0
  | b + 1, h => Nat.add_le_add (sumB_ge a X b (fun j hj => h j (Nat.lt_succ_of_lt hj))) (h b (Nat.lt_succ_self b))

mutual
theorem lv_sum (ρ : Nat → Nat → Bool ⊕ Nat) (b : Nat) (hρ : ∀ i, sumB (fun j => lvO (litOF (ρ j i))) b ≤ 1) :
    ∀ g : OF, sumB (fun j => lvO (subst (ρ j) g)) b ≤ lvO g
  | .var i => hρ i
  | .neg f => lv_sum ρ b hρ f
  | .andG l => lv_sumL ρ b hρ l
  | .orG l => lv_sumL ρ b hρ l
  | .modG _ l => lv_sumL ρ b hρ l
  | .orc l => lv_sumL ρ b hρ l
theorem lv_sumL (ρ : Nat → Nat → Bool ⊕ Nat) (b : Nat) (hρ : ∀ i, sumB (fun j => lvO (litOF (ρ j i))) b ≤ 1) :
    ∀ l : OFL, sumB (fun j => lvOL (substL (ρ j) l)) b ≤ lvOL l
  | .nil => by
    show sumB (fun _ => 0) b ≤ 0
    induction b with
    | zero => exact Nat.le_refl 0
    | succ b ih => exact ih (fun i => Nat.le_trans (Nat.le_add_right _ _) (hρ i))
  | .cons f l => by
    show sumB (fun j => lvO (subst (ρ j) f) + lvOL (substL (ρ j) l)) b ≤ lvO f + lvOL l
    rw [sumB_add]
    exact Nat.add_le_add (lv_sum ρ b hρ f) (lv_sumL ρ b hρ l)
end

/-- **Averaging lower bound.** -/
theorem avg_lb (ρ : Nat → Nat → Bool ⊕ Nat) (b X : Nat) (hρ : ∀ i, sumB (fun j => lvO (litOF (ρ j i))) b ≤ 1)
    (G : OF) (hX : ∀ j, j < b → X ≤ lvO (subst (ρ j) G)) : X * b ≤ lvO G :=
  Nat.le_trans (sumB_ge _ X b hX) (lv_sum ρ b hρ G)

end LibAccKrwAvg

#print axioms LibAccKrwAvg.sumB_add
#print axioms LibAccKrwAvg.sumB_ge
#print axioms LibAccKrwAvg.lv_sum
#print axioms LibAccKrwAvg.lv_sumL
#print axioms LibAccKrwAvg.avg_lb
