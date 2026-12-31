/-
  T194 (classifying topos), part 45. found/Gt45 — the universal model:
  for a geometric theory T whose sequents are in finite contexts, the
  universal structure on the countable syntactic site is a sheaf model of
  T, and it is generic: a sequent in a finite context holds in it exactly
  when it holds in every sheaf model of T.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Gt44

namespace Found

namespace Gt

open Sh

variable (T : Seq → Prop) (K : CP.Classical')

/-- the sequent's semantic consequence transported through Sem -/
theorem sem_ent {k : Nat} {φ ψ : GFm} (h : Ent T φ ψ) {A : SObj} {ρ : Nat → (SynCat T).Hom A U1}
    (hs : Sem T k A ρ φ) : Sem T k A ρ ψ :=
  fun N c σ v hA hv => h N c v (hs N c σ v hA hv)

theorem u_valid {k : Nat} {φ ψ : GFm} (hφ : FVg k φ) (hψ : FVg k ψ) (h : Ent T φ ψ) (A : SObj)
    (ρ : Nat → (SynCat T).Hom A U1) (f : force (JTc T K) (UStr T) A ρ φ) : force (JTc T K) (UStr T) A ρ ψ :=
  (truth_lemma T K ψ k hψ A ρ).2 (sem_ent T h ((truth_lemma T K φ k hφ A ρ).1 f))

/-- the universal model of T -/
def UModel (hT : ∀ σ, T σ → ∃ k, FVg k σ.lhs ∧ FVg k σ.rhs) : SModel T where
  D := SynCat T
  K := JTc T K
  M := UStr T
  sheaf := yo_sheaf T K U1
  closed := u_closed T K
  model := fun σ hσ A ρ f => match hT σ hσ with
    | ⟨_, hl, hr⟩ => u_valid T K hl hr (ent_ax hσ) A ρ f

/-- the context of m+1 variables satisfying φ, and its variables as elements -/
def ctxO (m : Nat) (φ : GFm) (hφ : FVg (m + 1) φ) : SObj := ⟨m + 1, φ, hφ⟩

def varE (m : Nat) (φ : GFm) (hφ : FVg (m + 1) φ) (i : Nat) (hi : i < m + 1) : (SynCat T).Hom (ctxO m φ hφ) U1 :=
  ⟨projF (ctxO m φ hφ) 1 i, proj_arr T (ctxO m φ hφ) U1 i hi (fun _ _ _ _ => trivial)⟩

def varV (m : Nat) (φ : GFm) (hφ : FVg (m + 1) φ) (i : Nat) : (SynCat T).Hom (ctxO m φ hφ) U1 :=
  match Nat.decLt i (m + 1) with
  | isTrue h => varE T m φ hφ i h
  | isFalse _ => varE T m φ hφ 0 (Nat.succ_pos m)

theorem varV_lt (m : Nat) (φ : GFm) (hφ : FVg (m + 1) φ) {i : Nat} (hi : i < m + 1) :
    varV T m φ hφ i = varE T m φ hφ i hi := by
  unfold varV
  match Nat.decLt i (m + 1) with
  | isTrue _ => rfl
  | isFalse h' => exact absurd hi h'

/-- genericity: a sequent in a finite context holds in the universal model iff in every sheaf model -/
theorem u_generic (hT : ∀ σ, T σ → ∃ k, FVg k σ.lhs ∧ FVg k σ.rhs) {k : Nat} {φ ψ : GFm}
    (hφ : FVg k φ) (hψ : FVg k ψ) :
    (∀ (A : SObj) (ρ : Nat → (SynCat T).Hom A U1),
      force (UModel T K hT).K (UModel T K hT).M A ρ φ → force (UModel T K hT).K (UModel T K hT).M A ρ ψ) ↔
    Ent T φ ψ := by
  refine ⟨fun h => ?_, fun h A ρ f => u_valid T K hφ hψ h A ρ f⟩
  have hφ' : FVg (k + 1) φ := fvg_mono φ hφ (Nat.le_succ k)
  have hψ' : FVg (k + 1) ψ := fvg_mono ψ hψ (Nat.le_succ k)
  let A := ctxO k φ hφ'
  let ρ := varV T k φ hφ'
  have hvar : ∀ (N : SModel T) c (σ v : Nat → (N.M.P.obj c).car), ∀ i, i < k + 1 →
      (force N.K N.M c (extV N.M σ (v i)) (ρ i).1 ↔ force N.K N.M c σ φ ∧ (N.M.P.obj c).eqv (v i) (σ i)) :=
    fun N c σ v i hi => by
      show force N.K N.M c (extV N.M σ (v i)) (varV T k φ hφ' i).1 ↔ _
      rw [varV_lt T k φ hφ' hi]
      exact (force_projF N.K N.M A 1 i σ [v i] rfl).trans
        ⟨fun ⟨h1, h2⟩ => ⟨h1, by have q := h2 0 Nat.zero_lt_one; rw [Nat.zero_add] at q; exact q⟩,
         fun ⟨h1, h2⟩ => ⟨h1, fun j hj => match j, hj with
          | 0, _ => by rw [Nat.zero_add]; exact h2
          | j + 1, hj => absurd (Nat.lt_of_succ_lt_succ hj) (Nat.not_lt_zero j)⟩⟩
  have sφ : Sem T (k + 1) A ρ φ := fun N c σ v hA hv =>
    force_agree N.K N.M φ (k + 1) hφ' (fun i hi => (N.M.P.obj c).symm ((hvar N c σ v i hi).1 (hv i hi)).2) hA
  have fψ := h A ρ ((truth_lemma T K φ (k + 1) hφ' A ρ).2 sφ)
  have sψ := (truth_lemma T K ψ (k + 1) hψ' A ρ).1 fψ
  exact fun N c v f => sψ N c v v f (fun i hi => (hvar N c v v i hi).2 ⟨f, (N.M.P.obj c).refl _⟩)

end Gt

end Found

#print axioms Found.Gt.sem_ent
#print axioms Found.Gt.u_valid
#print axioms Found.Gt.UModel
#print axioms Found.Gt.u_generic
#print axioms Found.Gt.varV_lt
