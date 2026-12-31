/-
  T194 (classifying topos), part 19. found/Gt19 — projection arrows in the
  syntactic category: for an object P and a block of q of its variables
  starting at o (o + q ≤ |P|) such that P.φ implies Q.φ of the block, the
  formula P.φ(x̄) ∧ ȳ = (block of x̄) is an arrow P → Q.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Gt18

namespace Found

namespace Gt

open Sh

/-- x_i = x_{i + off} for i < n -/
def eqOff (n off : Nat) : GFm := conjG (lmapG (fun i => GFm.eq i (i + off)) (rangeG n))

variable {C : ECat.{0, 0}} (J : GTop C) (M : @GStr C)

theorem force_eqOff {c : C.Ob} (n off : Nat) (ρ : Nat → (M.P.obj c).car) :
    force J M c ρ (eqOff n off) ↔ ∀ i, i < n → (M.P.obj c).eqv (ρ i) (ρ (i + off)) :=
  (force_conjG J M ρ _).trans ⟨fun h i hi => h _ (lmapG_mem _ _ (rangeG_mem n i hi)),
    fun h x hx => match mem_lmapG _ hx with
      | ⟨i, hi, e⟩ => by rw [e]; exact h i (mem_rangeG n i hi)⟩

theorem fv_eqOff (n off k : Nat) (h : n + off ≤ k) : FVg k (eqOff n off) :=
  fv_conjG _ _ (fun x hx => match mem_lmapG _ hx with
    | ⟨i, hi, e⟩ => by
      rw [e]
      have hi' := mem_rangeG n i hi
      exact ⟨Nat.lt_of_lt_of_le hi' (Nat.le_trans (Nat.le_add_right n off) h),
        Nat.lt_of_lt_of_le (Nat.add_lt_add_right hi' off) h⟩)

variable (T : Seq → Prop)

def projF (P : SObj) (q o : Nat) : GFm := .conj (renG (· + q) P.φ) (eqOff q (q + o))

theorem proj_arr (P Q : SObj) (o : Nat) (hb : o + Q.n ≤ P.n)
    (hQ : ∀ (N : SModel T) c (ρ : Nat → (N.M.P.obj c).car), force N.K N.M c ρ P.φ →
      force N.K N.M c (fun i => ρ (i + o)) Q.φ) : IsArr T P Q (projF P Q.n o) := by
  refine ⟨⟨fv_ren P.φ (fun i hi => by rw [Nat.add_comm Q.n P.n]; exact Nat.add_lt_add_right hi Q.n) P.fv, fv_eqOff Q.n (Q.n + o) (Q.n + P.n)
    (Nat.add_le_add_left (by rw [Nat.add_comm Q.n o]; exact hb) Q.n)⟩, ?_, ?_, ?_⟩
  · intro N c ρ ys hl ⟨h1, h2⟩
    have hφ : force N.K N.M c ρ P.φ :=
      force_eqval N.K N.M (shift_val N.M ρ ys Q.n hl) P.φ ((force_ren N.K N.M P.φ _ _).1 h1)
    have eb := (force_eqOff N.K N.M Q.n (Q.n + o) _).1 h2
    refine ⟨hφ, force_agree N.K N.M Q.φ Q.n Q.fv (fun i hi => ?_) (hQ N c ρ hφ)⟩
    have e := eb i hi
    rw [← Nat.add_assoc, Nat.add_right_comm i Q.n o, shift_val N.M ρ ys Q.n hl (i + o)] at e
    exact (N.M.P.obj c).symm e
  · intro N c ρ hφ
    have hwl := len_witL N.M (fun i => ρ (i + o)) Q.n
    refine exN_of N.K N.M _ Q.n ρ (witL N.M (fun i => ρ (i + o)) Q.n) hwl ⟨?_, ?_⟩
    · exact (force_ren N.K N.M P.φ _ _).2 (force_eqval N.K N.M
        (fun i => (shift_val N.M ρ _ Q.n hwl i).symm) P.φ hφ)
    · refine (force_eqOff N.K N.M Q.n (Q.n + o) _).2 (fun i hi => ?_)
      rw [witL_val N.M _ Q.n ρ i hi, ← Nat.add_assoc, Nat.add_right_comm i Q.n o, shift_val N.M ρ _ Q.n hwl (i + o)]
      exact (N.M.P.obj c).refl _
  · intro N c ρ ys ys' hl hl' ⟨_, e1⟩ ⟨_, e2⟩ i hi
    have a1 := (force_eqOff N.K N.M Q.n (Q.n + o) _).1 e1 i hi
    have a2 := (force_eqOff N.K N.M Q.n (Q.n + o) _).1 e2 i hi
    rw [← Nat.add_assoc, Nat.add_right_comm i Q.n o, shift_val N.M ρ ys Q.n hl (i + o)] at a1
    rw [← Nat.add_assoc, Nat.add_right_comm i Q.n o, shift_val N.M ρ ys' Q.n hl' (i + o)] at a2
    exact (N.M.P.obj c).trans a1 ((N.M.P.obj c).symm a2)

end Gt

end Found

#print axioms Found.Gt.force_eqOff
#print axioms Found.Gt.proj_arr
#print axioms Found.Gt.fv_eqOff
