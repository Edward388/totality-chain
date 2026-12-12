/-
  T172. found/Conditional — conditional / counterfactual logic as a point:
  a selection function on the relation-coordinate worlds,
  A > B at w :⟺ f(w, A) ⊆ B, with success f(w, A) ⊆ A.
  * Identity A > A holds; antecedent strengthening fails (countermodel),
    so > is not strict implication (□(A → B) would strengthen).

  Lean 4 core only, hand-written proofs, no axioms.
-/

namespace Found

namespace Cond

universe u

variable {W : Type u}

structure Sel (W : Type u) where
  f : W → (W → Prop) → (W → Prop)
  success : ∀ w A x, f w A x → A x

def cond (S : Sel W) (A B : W → Prop) (w : W) : Prop := ∀ x, S.f w A x → B x

theorem identity (S : Sel W) (A : W → Prop) (w : W) : cond S A A w := fun x h => S.success w A x h

/-- prefer the world `true` whenever the antecedent allows it -/
def sel : Sel Bool where
  f _ P x := P x ∧ (P true → x = true)
  success _ _ _ h := h.1

theorem no_strengthening :
    cond sel (fun _ => True) (fun x => x = true) false ∧
    ¬ cond sel (fun x => True ∧ x = false) (fun x => x = true) false :=
  ⟨fun _ h => h.2 trivial,
   fun h => Bool.noConfusion (h false ⟨⟨trivial, rfl⟩, fun hp => Bool.noConfusion hp.2⟩)⟩

end Cond

end Found

#print axioms Found.Cond.identity
#print axioms Found.Cond.no_strengthening
