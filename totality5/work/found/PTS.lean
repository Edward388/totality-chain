/-
  T181. found/PTS — pure type systems as a point: the specification
  (sorts S, axioms A ⊆ S×S, rules R ⊆ S×S×S) is the parameter; the λ-cube
  is the family of specifications over sorts {*, □} with axiom * : □ and
  rules (*,*) plus any subset of {(□,*), (*,□), (□,□)}:
    λ→, λ2 (System F), λP (LF), λω, λP2, λPω, λω (Fω), λC (CoC).
  * PTS typing over an arbitrary specification (de Bruijn terms; substitution
    and conversion are parameters too, so nothing depends on a particular
    calculus).
  * Cube edges = specification inclusion, and derivability is monotone along
    inclusion: every judgment of λ→ holds in λ2, …, all in λC.
  Strong normalization of λC (and Gödel's T, T182/HAomega) are cited / T79.

  Lean 4 core only, hand-written proofs, no axioms.
-/

namespace Found

namespace PTS

inductive Tm (S : Type) where
  | sort : S → Tm S
  | var : Nat → Tm S
  | pi : Tm S → Tm S → Tm S
  | lam : Tm S → Tm S → Tm S
  | app : Tm S → Tm S → Tm S

structure Spec (S : Type) where
  ax : S → S → Prop
  rule : S → S → S → Prop

/-- the operations a calculus supplies: lifting/substitution and conversion -/
structure Ops (S : Type) where
  lookup : List (Tm S) → Nat → Option (Tm S)
  inst : Tm S → Tm S → Tm S          -- B[a/0]
  conv : Tm S → Tm S → Prop

inductive Der {S : Type} (P : Spec S) (O : Ops S) : List (Tm S) → Tm S → Tm S → Prop where
  | ax {Γ s t} : P.ax s t → Der P O Γ (.sort s) (.sort t)
  | var {Γ n A} : O.lookup Γ n = some A → Der P O Γ (.var n) A
  | pi {Γ A B s₁ s₂ s₃} : P.rule s₁ s₂ s₃ → Der P O Γ A (.sort s₁) → Der P O (A :: Γ) B (.sort s₂) →
      Der P O Γ (.pi A B) (.sort s₃)
  | lam {Γ A b B s} : Der P O (A :: Γ) b B → Der P O Γ (.pi A B) (.sort s) →
      Der P O Γ (.lam A b) (.pi A B)
  | app {Γ f a A B} : Der P O Γ f (.pi A B) → Der P O Γ a A → Der P O Γ (.app f a) (O.inst B a)
  | conv {Γ a A B s} : Der P O Γ a A → O.conv A B → Der P O Γ B (.sort s) → Der P O Γ a B

def Sub {S : Type} (P Q : Spec S) : Prop :=
  (∀ s t, P.ax s t → Q.ax s t) ∧ (∀ a b c, P.rule a b c → Q.rule a b c)

/-- derivability is monotone along specification inclusion -/
theorem mono {S : Type} {P Q : Spec S} (O : Ops S) (h : Sub P Q) {Γ a A} (d : Der P O Γ a A) :
    Der Q O Γ a A := by
  induction d with
  | ax hx => exact .ax (h.1 _ _ hx)
  | var e => exact .var e
  | pi r _ _ ih1 ih2 => exact .pi (h.2 _ _ _ r) ih1 ih2
  | lam _ _ ih1 ih2 => exact .lam ih1 ih2
  | app _ _ ih1 ih2 => exact .app ih1 ih2
  | conv _ c _ ih1 ih2 => exact .conv ih1 c ih2

/-! ## the λ-cube -/

inductive Srt where
  | star : Srt
  | box : Srt

/-- a cube vertex: which of (□,*), (*,□), (□,□) are allowed -/
structure Vertex where
  poly : Bool     -- (□,*)  terms depending on types (λ2)
  dep : Bool      -- (*,□)  types depending on terms (λP)
  ops : Bool      -- (□,□)  types depending on types (λω)

def allowed (v : Vertex) : Srt → Srt → Bool
  | .star, .star => true
  | .box, .star => v.poly
  | .star, .box => v.dep
  | .box, .box => v.ops

def cube (v : Vertex) : Spec Srt where
  ax s t := s = .star ∧ t = .box
  rule a b c := allowed v a b = true ∧ c = b

def le (v w : Vertex) : Prop :=
  (v.poly = true → w.poly = true) ∧ (v.dep = true → w.dep = true) ∧ (v.ops = true → w.ops = true)

theorem cube_sub (v w : Vertex) (h : le v w) : Sub (cube v) (cube w) :=
  ⟨fun _ _ x => x, fun a b c ⟨hr, e⟩ => ⟨by
    cases a <;> cases b
    · exact hr
    · exact h.2.1 hr
    · exact h.1 hr
    · exact h.2.2 hr, e⟩⟩

def lamArrow : Vertex := ⟨false, false, false⟩
def lamC : Vertex := ⟨true, true, true⟩

theorem bottom_le (v : Vertex) : le lamArrow v :=
  ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩

theorem le_top (v : Vertex) : le v lamC := ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- every judgment of any cube system holds in the calculus of constructions -/
theorem into_CoC (O : Ops Srt) (v : Vertex) {Γ a A} (d : Der (cube v) O Γ a A) : Der (cube lamC) O Γ a A :=
  mono O (cube_sub v lamC (le_top v)) d

/-- and λ→ embeds into every vertex -/
theorem from_arrow (O : Ops Srt) (v : Vertex) {Γ a A} (d : Der (cube lamArrow) O Γ a A) : Der (cube v) O Γ a A :=
  mono O (cube_sub lamArrow v (bottom_le v)) d

end PTS

end Found

#print axioms Found.PTS.mono
#print axioms Found.PTS.cube_sub
#print axioms Found.PTS.into_CoC
#print axioms Found.PTS.from_arrow
#print axioms Found.PTS.bottom_le
#print axioms Found.PTS.le_top
