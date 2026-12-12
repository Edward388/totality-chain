/-
  T89 (Friedman), part 11. found/Fz6 — Friedman's theorem (1973):
  * every model of ZF∖Ext gives the model (D, ∈⋆) of ZF(B0);
  * hence (soundness and completeness) ZF ⊢ φ implies ZF∖Ext ⊢ φ⋆;
  * with the double-negation interpretation (found/DNeg5): ZF ⊢ φ implies
    IZF∖Ext ⊢ (φ⋆)* intuitionistically — ZF is interpreted in the
    intuitionistic set theory IZF∖Ext.

  Lean 4 core only, hand-written proofs, no axioms (classical logic only as
  the parameter K, for the classical side).
-/
import found.Fz5
import found.NbgZ5

namespace Found

namespace FZ

open FO FOCT NBGc DN

theorem model_s (M : EM) (K : CP.Classical') : ∀ φ, ZF B0 φ → ∀ v : Nat → M.D, Sat (Rs M) φ v := by
  intro φ hφ v
  match hφ with
  | .inl e =>
    rw [e]
    exact fun _ _ hco _ hxw => memS_l M (memS_ext M (fun z => ⟨(hco z).1, (hco z).2⟩)) hxw
  | .inr (.inl hb) =>
    match hb with
    | .inl e =>
      rw [e]
      exact fun a b => match pair_s M a b with
        | ⟨c, hc⟩ => ⟨c, fun u => ⟨fun h => ((hc u).1 h).elim (fun x => .inl ((eqF_sim M).2 x)) (fun x => .inr ((eqF_sim M).2 x)),
            fun h => (hc u).2 (h.elim (fun x => .inl ((eqF_sim M).1 x)) (fun x => .inr ((eqF_sim M).1 x)))⟩⟩
    | .inr (.inl e) =>
      rw [e]
      exact fun a => match union_s M a with
        | ⟨c, hc⟩ => ⟨c, fun u => ⟨fun h => (hc u).1 h, fun h => (hc u).2 h⟩⟩
    | .inr (.inr (.inl e)) =>
      rw [e]
      exact fun a => match power_s M a with
        | ⟨c, hc⟩ => ⟨c, fun u => ⟨fun h => (hc u).1 h, fun h => (hc u).2 h⟩⟩
    | .inr (.inr (.inr e)) =>
      rw [e]
      exact match inf_s M with
        | ⟨w, he, hs⟩ => ⟨w, he, fun x hx => match hs x hx with
          | ⟨y, hy, hy'⟩ => ⟨y, hy, fun s => ⟨fun h => ((hy' s).1 h).elim .inl (fun e' => .inr ((eqF_sim M).2 e')),
              fun h => (hy' s).2 (h.elim .inl (fun e' => .inr ((eqF_sim M).1 e')))⟩⟩⟩
  | .inr (.inr (.inl ⟨θ, hl, e⟩)) =>
    rw [e]
    intro x hpre
    have eA : ∀ w z z', Sat (Rs M) (ren (r3 2 1) θ) (ext (ext (ext (ext v x) w) z) z') ↔ Sat (Rs M) θ (ext (ext v z) w) :=
      fun _ _ _ => (sat_ren (Rs M) θ _ _).trans (sat_ext (Rs M) θ (fun n => match n with
        | 0 => rfl
        | 1 => rfl
        | _ + 2 => rfl))
    have eB : ∀ w z z', Sat (Rs M) (ren (r3 2 0) θ) (ext (ext (ext (ext v x) w) z) z') ↔ Sat (Rs M) θ (ext (ext v z') w) :=
      fun _ _ _ => (sat_ren (Rs M) θ _ _).trans (sat_ext (Rs M) θ (fun n => match n with
        | 0 => rfl
        | 1 => rfl
        | _ + 2 => rfl))
    have eC : ∀ y z w, Sat (Rs M) (ren (r3 0 1) θ) (ext (ext (ext (ext v x) y) z) w) ↔ Sat (Rs M) θ (ext (ext v z) w) :=
      fun _ _ _ => (sat_ren (Rs M) θ _ _).trans (sat_ext (Rs M) θ (fun n => match n with
        | 0 => rfl
        | 1 => rfl
        | _ + 2 => rfl))
    match repl_s M K hl v x (fun w hw z z' h1 h2 =>
        (eqF_sim M (v := ext (ext (ext (ext v x) w) z) z') (i := 1) (j := 0)).1
          (hpre w hw z z' ⟨(eA w z z').2 h1, (eB w z z').2 h2⟩)) with
    | ⟨y, hy⟩ => exact ⟨y, fun z => ⟨fun hz => match (hy z).1 hz with
        | ⟨w, h1, h2⟩ => ⟨w, h1, (eC y z w).2 h2⟩,
      fun ⟨w, h1, h2⟩ => (hy z).2 ⟨w, h1, (eC y z w).1 h2⟩⟩⟩
  | .inr (.inr (.inr ⟨θ, hl, e⟩)) =>
    rw [e]
    intro hx
    have e1 : ∀ x y, Sat (Rs M) (ren (up Nat.succ) θ) (ext (ext v x) y) ↔ Sat (Rs M) θ (ext v y) := fun _ _ =>
      (sat_ren (Rs M) θ _ _).trans (sat_ext (Rs M) θ (fun n => match n with
        | 0 => rfl
        | _ + 1 => rfl))
    match found_s M K hl v hx with
    | ⟨x, h1, h2⟩ => exact ⟨x, h1, fun y hy ht => h2 y hy ((e1 x y).1 ht)⟩

/-- ZF ⊢ φ ⇒ ZF∖Ext ⊢ φ⋆ -/
theorem zf_zfe (K : CP.Classical') {φ : Fm} (hl : L0 φ) (h : PC (ZF B0) [] φ) : PC ZFE [] (star K φ) :=
  completenessT ZFE K (fun D R v hM _ =>
    let M : EM := ⟨D, R, hM, v 0⟩
    (star_sat M K φ hl v).2 (soundnessT (ZF B0) K h D (Rs M) v (model_s M K) (fun _ m => nomatch m)))

/-- Friedman: ZF ⊢ φ ⇒ IZF∖Ext ⊢ (φ⋆)* (intuitionistically) -/
theorem friedman (K : CP.Classical') {φ : Fm} (hl : L0 φ) (h : PC (ZF B0) [] φ) : IPC ZFE [] (gg (star K φ)) :=
  zfe_izfe (zf_zfe K hl h)

end FZ

end Found

#print axioms Found.FZ.model_s
#print axioms Found.FZ.zf_zfe
#print axioms Found.FZ.friedman
