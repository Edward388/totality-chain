/-
  T72. found/TemporalEpistemic — tense and epistemic logic as operators on
  the predicate lattice Ω^W of a frame.

  * Tense: G ψ (always in the future), H ψ (always in the past), F, P their
    duals.  Condition: they come in Galois adjunctions  P ⊣ G  and  F ⊣ H
    (the same adjunction ∃_f ⊣ f* ⊣ ∀_f pattern as quantifiers, for the
    relation R); hence φ → G P φ, φ → H F φ, and monotonicity.
  * Epistemic S5_n: knowledge K_i on equivalence frames satisfies T, 4, 5;
    everybody-knows E, and common knowledge C φ is the greatest fixed point
    of ψ ↦ E (φ ∧ ψ) (post-fixed, and above every post-fixed point).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Modal

namespace Found

namespace Tense

variable {W : Type} (R : W → W → Prop)

def G (ψ : W → Prop) : W → Prop := fun w => ∀ v, R w v → ψ v
def H (ψ : W → Prop) : W → Prop := fun w => ∀ v, R v w → ψ v
def F (φ : W → Prop) : W → Prop := fun w => ∃ v, R w v ∧ φ v
def P (φ : W → Prop) : W → Prop := fun w => ∃ v, R v w ∧ φ v

def Le (φ ψ : W → Prop) : Prop := ∀ w, φ w → ψ w

/-- P ⊣ G -/
theorem P_adj_G (φ ψ : W → Prop) : Le (P R φ) ψ ↔ Le φ (G R ψ) :=
  ⟨fun h w x v r => h v ⟨w, r, x⟩, fun h w ⟨v, r, x⟩ => h v x w r⟩

/-- F ⊣ H -/
theorem F_adj_H (φ ψ : W → Prop) : Le (F R φ) ψ ↔ Le φ (H R ψ) :=
  ⟨fun h w x v r => h v ⟨w, r, x⟩, fun h w ⟨v, r, x⟩ => h v x w r⟩

/-- tense axiom φ → G P φ (unit of P ⊣ G) -/
theorem unit_GP (φ : W → Prop) : Le φ (G R (P R φ)) := (P_adj_G R φ (P R φ)).mp (fun _ x => x)

/-- tense axiom φ → H F φ (unit of F ⊣ H) -/
theorem unit_HF (φ : W → Prop) : Le φ (H R (F R φ)) := (F_adj_H R φ (F R φ)).mp (fun _ x => x)

/-- counits: P G ψ → ψ and F H ψ → ψ -/
theorem counit_PG (ψ : W → Prop) : Le (P R (G R ψ)) ψ := (P_adj_G R (G R ψ) ψ).mpr (fun _ x => x)
theorem counit_FH (ψ : W → Prop) : Le (F R (H R ψ)) ψ := (F_adj_H R (H R ψ) ψ).mpr (fun _ x => x)

theorem G_mono {φ ψ : W → Prop} (h : Le φ ψ) : Le (G R φ) (G R ψ) := fun _ x v r => h v (x v r)

/-- G preserves meets (axiom K) -/
theorem G_and (φ ψ : W → Prop) : Le (fun w => G R φ w ∧ G R ψ w) (G R (fun w => φ w ∧ ψ w)) :=
  fun _ x v r => ⟨x.1 v r, x.2 v r⟩

end Tense

namespace Epist

variable {W A : Type} (R : A → W → W → Prop)

def K (i : A) (φ : W → Prop) : W → Prop := fun w => ∀ v, R i w v → φ v

def E (φ : W → Prop) : W → Prop := fun w => ∀ i v, R i w v → φ v

inductive Reach : W → W → Prop where
  | one {i w v} : R i w v → Reach w v
  | step {i w u v} : R i w u → Reach u v → Reach w v

def C (φ : W → Prop) : W → Prop := fun w => ∀ v, Reach R w v → φ v

/-- knowledge on equivalence frames: T, 4, 5 -/
theorem K_T (i : A) (hr : Modal.Refl (R i)) (φ : W → Prop) (w : W) : K R i φ w → φ w :=
  fun h => h w (hr w)

theorem K_4 (i : A) (ht : Modal.Trans (R i)) (φ : W → Prop) (w : W) : K R i φ w → K R i (K R i φ) w :=
  fun h v r u r' => h u (ht w v u r r')

theorem K_5 (i : A) (he : Modal.Eucl (R i)) (φ : W → Prop) (w : W) :
    (∃ v, R i w v ∧ φ v) → K R i (fun u => ∃ v, R i u v ∧ φ v) w :=
  fun ⟨v, r, x⟩ u r' => ⟨v, he w u v r' r, x⟩

/-- common knowledge is a post-fixed point of ψ ↦ E (φ ∧ ψ) -/
theorem C_fix (φ : W → Prop) (w : W) : C R φ w → E R (fun v => φ v ∧ C R φ v) w :=
  fun h _ v r => ⟨h v (.one r), fun u k => h u (.step r k)⟩

/-- and it is the greatest one (induction rule) -/
theorem C_greatest (φ ψ : W → Prop) (hψ : ∀ w, ψ w → E R (fun v => φ v ∧ ψ v) w) :
    ∀ w, ψ w → C R φ w := by
  intro w x v k
  induction k with
  | one r => exact (hψ _ x _ _ r).1
  | step r _ ih => exact ih (hψ _ x _ _ r).2

/-- C φ implies everybody knows φ -/
theorem C_E (φ : W → Prop) (w : W) : C R φ w → E R φ w := fun h _ v r => h v (.one r)

end Epist

end Found

#print axioms Found.Tense.P_adj_G
#print axioms Found.Tense.F_adj_H
#print axioms Found.Tense.unit_GP
#print axioms Found.Tense.unit_HF
#print axioms Found.Tense.counit_PG
#print axioms Found.Tense.counit_FH
#print axioms Found.Tense.G_mono
#print axioms Found.Tense.G_and
#print axioms Found.Epist.K_T
#print axioms Found.Epist.K_4
#print axioms Found.Epist.K_5
#print axioms Found.Epist.C_fix
#print axioms Found.Epist.C_greatest
#print axioms Found.Epist.C_E
