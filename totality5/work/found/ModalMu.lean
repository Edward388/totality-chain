/-
  T171. found/ModalMu — the modal μ-calculus as a point: least and greatest
  fixed points of monotone operators on the predicate lattice Ω^W of the
  relation coordinate (Knaster–Tarski, impredicative form).

  * lfp f := ⋂ {P | f P ⊆ P}, gfp f := ⋃ {P | P ⊆ f P}; fixed points, least /
    greatest, induction and coinduction rules.
  * EF p = μX. p ∨ ◇X is reachability along R* (T138's star) — the line
    μ-calculus ↔ CTL/PDL.

  Lean 4 core only, hand-written proofs, no axioms.
  CIC dependence: impredicative Prop (the ∀ P in lfp).
-/
import found.Dynamic

namespace Found

namespace Mu

universe u

variable {W : Type u}

def Le (P Q : W → Prop) : Prop := ∀ w, P w → Q w

def Mono (f : (W → Prop) → (W → Prop)) : Prop := ∀ {P Q}, Le P Q → Le (f P) (f Q)

def lfp (f : (W → Prop) → (W → Prop)) : W → Prop := fun w => ∀ P, Le (f P) P → P w
def gfp (f : (W → Prop) → (W → Prop)) : W → Prop := fun w => ∃ P, Le P (f P) ∧ P w

variable {f : (W → Prop) → (W → Prop)} (hf : Mono f)

theorem lfp_induct (P : W → Prop) (h : Le (f P) P) : Le (lfp f) P := fun _ x => x P h

include hf in
theorem f_lfp_le : Le (f (lfp f)) (lfp f) :=
  fun _ x P hP => hP _ (hf (lfp_induct P hP) _ x)

include hf in
theorem lfp_le_f : Le (lfp f) (f (lfp f)) :=
  lfp_induct _ (hf (f_lfp_le hf))

theorem gfp_coinduct (P : W → Prop) (h : Le P (f P)) : Le P (gfp f) := fun _ x => ⟨P, h, x⟩

include hf in
theorem gfp_le_f : Le (gfp f) (f (gfp f)) :=
  fun w ⟨P, hP, x⟩ => hf (gfp_coinduct P hP) w (hP w x)

include hf in
theorem f_le_gfp : Le (f (gfp f)) (gfp f) :=
  gfp_coinduct _ (hf (gfp_le_f hf))

/-! ## EF p = μX. p ∨ ◇X = reachability -/

variable (R : W → W → Prop) (p : W → Prop)

def efOp (X : W → Prop) : W → Prop := fun w => p w ∨ ∃ v, R w v ∧ X v

theorem efOp_mono : Mono (efOp R p) :=
  fun h _ x => x.elim Or.inl (fun ⟨v, r, hv⟩ => Or.inr ⟨v, r, h v hv⟩)

def reach (w : W) : Prop := ∃ v, Dyn.star R w v ∧ p v

theorem ef_eq_reach (w : W) : lfp (efOp R p) w ↔ reach R p w := by
  constructor
  · intro h
    exact h (reach R p) (fun x hx => hx.elim (fun hp => ⟨x, .refl x, hp⟩)
      (fun ⟨v, r, ⟨u, s, hu⟩⟩ => ⟨u, .step r s, hu⟩))
  · intro ⟨v, s, hv⟩
    induction s with
    | refl x => exact f_lfp_le (efOp_mono R p) x (Or.inl hv)
    | step r _ ih => exact f_lfp_le (efOp_mono R p) _ (Or.inr ⟨_, r, ih hv⟩)

end Mu

end Found

#print axioms Found.Mu.lfp_induct
#print axioms Found.Mu.f_lfp_le
#print axioms Found.Mu.lfp_le_f
#print axioms Found.Mu.gfp_coinduct
#print axioms Found.Mu.gfp_le_f
#print axioms Found.Mu.f_le_gfp
#print axioms Found.Mu.ef_eq_reach
#print axioms Found.Mu.efOp_mono
