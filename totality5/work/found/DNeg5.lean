/-
  T89 (Friedman), part 5. found/DNeg5 — the double-negation interpretation
  of ZF∖Ext in IZF∖Ext: if ZF∖Ext proves φ classically from hypotheses S,
  then IZF∖Ext proves the Gödel–Gentzen translation φ* intuitionistically
  from the translated hypotheses. (Each axiom closure used is replaced by
  the closure of the axiom of IZF∖Ext that implies its translation.)

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.DNeg4

namespace Found

namespace DN

open FO FOCT NBGc

/-- closures are monotone -/
theorem clo_mono {X Y : Fm} (h : ∀ Γ, Pf Γ (.imp X Y)) : (j : Nat) → ∀ Γ, Pf Γ (.imp (clo j X) (clo j Y))
  | 0, Γ => h Γ
  | j + 1, Γ => .impI (.allI (.impE (clo_mono h j _) (by
      have d := Pf.allE (Γ := sh (Fm.all (clo j X) :: Γ)) 0 (Pf.hyp (a := Fm.all (ren (up Nat.succ) (clo j X))) (.head _))
      rw [inst0_shift] at d
      exact d)))

theorem ren_imp_pf {X Y : Fm} (h : ∀ Γ, Pf Γ (.imp X Y)) (σ : Nat → Nat) : ∀ Γ, Pf Γ (.imp (ren σ X) (ren σ Y)) :=
  fun _ => weaken (pf_ren (h []) σ) (fun _ m => nomatch m)

theorem gg_cloT (j : Nat) (a : Fm) : gg (FOCT.clo j a) = clo j (gg a) := gg_clo j a

/-- the IZF∖Ext closures that derive the translated axiom closures of a context -/
theorem exists_E : (Δ : List Fm) → CtxT ZFE Δ →
    ∃ E : List Fm, (∀ δ, δ ∈ E → ∃ j b σ, ZFE b ∧ δ = clo j (ren σ b)) ∧ ∀ δ, δ ∈ Δ → Pf E (gg δ)
  | [], _ => ⟨[], (fun _ m => nomatch m), (fun _ m => nomatch m)⟩
  | δ :: Δ, h => by
    obtain ⟨E0, hE0, dE0⟩ := exists_E Δ (fun x m => h x (.tail _ m))
    obtain ⟨j, a, ha, e⟩ := h δ (.head _)
    cases ha with
    | inl hl =>
      obtain ⟨b, eb⟩ := hl
      refine ⟨E0, hE0, fun x m => ?_⟩
      cases m with
      | head => rw [e, gg_cloT, eb]; exact clo_pf (fun Γ => gg_lem b Γ) j _
      | tail _ m' => exact dE0 x m'
    | inr hr =>
      obtain ⟨b, σ, hb, eb⟩ := hr
      obtain ⟨b', hb', imp⟩ := ax_gg hb
      refine ⟨clo j (ren σ b') :: E0, fun x m => ?_, fun x m => ?_⟩
      · cases m with
        | head => exact ⟨j, b', σ, hb', rfl⟩
        | tail _ m' => exact hE0 x m'
      · cases m with
        | head =>
          rw [e, gg_cloT, eb, ← ren_gg]
          exact .impE (clo_mono (ren_imp_pf imp σ) j _) (.hyp (.head _))
        | tail _ m' => exact weaken (dE0 x m') (sub_tl1 _ _)

/-- Friedman's second interpretation: ZF∖Ext ⊢ φ ⇒ IZF∖Ext ⊢ φ* -/
theorem zfe_izfe {S : List Fm} {φ : Fm} (h : PC ZFE S φ) : IPC ZFE (ggL S) (gg φ) :=
  match h with
  | ⟨Δ, cΔ, d⟩ =>
  match exists_E Δ cΔ with
  | ⟨E, hE, dE⟩ =>
    have d' : Pf (ggL Δ ++ (E ++ ggL S)) (gg φ) := weaken (by have := gg_pf d; rw [ggL_app] at this; exact this)
      (fun x m => (mem_app_inv' _ _ m).elim (fun m1 => mem_app_l' _ _ m1)
        (fun m2 => mem_app_r' _ _ (mem_app_r' _ _ m2)))
    have hD : ∀ δ, δ ∈ ggL Δ → Pf (E ++ ggL S) δ := by
      have aux : ∀ (L : List Fm), (∀ x, x ∈ L → Pf E (gg x)) → ∀ δ, δ ∈ ggL L → Pf (E ++ ggL S) δ := by
        intro L
        induction L with
        | nil => intro _ _ m; exact nomatch m
        | cons x L ih =>
          intro hL δ m
          cases m with
          | head => exact weaken (hL x (.head _)) (fun _ m => mem_app_l' _ _ m)
          | tail _ m' => exact ih (fun y my => hL y (.tail _ my)) δ m'
      exact aux Δ dE
    ⟨E, hE, cut_list (ggL Δ) hD d'⟩

end DN

end Found

#print axioms Found.DN.clo_mono
#print axioms Found.DN.ren_imp_pf
#print axioms Found.DN.exists_E
#print axioms Found.DN.zfe_izfe
#print axioms Found.DN.gg_cloT
