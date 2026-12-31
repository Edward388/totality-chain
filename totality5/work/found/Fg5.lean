/-
  T185 (Fagin: NP = ESO), part 5. found/Fg5 — renaming of variables in
  first-order formulas, and first-order definable predicates of finite
  structures with valuations, closed under the connectives, bounded
  quantifiers and renamings (so constraints can be written semantically).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Fg4

namespace Found

namespace Fg

open Gt

def liftR (σ : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => σ k + 1

def renF : (Nat → Nat) → FFm → FFm
  | σ, .rel i args => .rel i (lmapG σ args)
  | σ, .eq a b => .eq (σ a) (σ b)
  | σ, .neg φ => .neg (renF σ φ)
  | σ, .conj φ ψ => .conj (renF σ φ) (renF σ ψ)
  | σ, .disj φ ψ => .disj (renF σ φ) (renF σ ψ)
  | σ, .ex φ => .ex (renF (liftR σ) φ)
  | σ, .all φ => .all (renF (liftR σ) φ)

theorem sat_ren (A : FStr) : (φ : FFm) → ∀ (σ : Nat → Nat) (v : Nat → Nat),
    (Sat A v (renF σ φ) ↔ Sat A (fun k => v (σ k)) φ)
  | .rel i args, σ, v => by
    show A.rel i (lmapG v (lmapG σ args)) = true ↔ A.rel i (lmapG (fun k => v (σ k)) args) = true
    rw [lmap_comp_eq σ v _ (fun _ => rfl) args]
  | .eq a b, _, _ => Iff.rfl
  | .neg φ, σ, v => ⟨fun h h' => h ((sat_ren A φ σ v).2 h'), fun h h' => h ((sat_ren A φ σ v).1 h')⟩
  | .conj φ ψ, σ, v => ⟨fun ⟨x, y⟩ => ⟨(sat_ren A φ σ v).1 x, (sat_ren A ψ σ v).1 y⟩,
      fun ⟨x, y⟩ => ⟨(sat_ren A φ σ v).2 x, (sat_ren A ψ σ v).2 y⟩⟩
  | .disj φ ψ, σ, v => ⟨fun h => h.elim (fun x => .inl ((sat_ren A φ σ v).1 x)) (fun y => .inr ((sat_ren A ψ σ v).1 y)),
      fun h => h.elim (fun x => .inl ((sat_ren A φ σ v).2 x)) (fun y => .inr ((sat_ren A ψ σ v).2 y))⟩
  | .ex φ, σ, v =>
    have hc : ∀ x k, consV v x (liftR σ k) = consV (fun k => v (σ k)) x k := fun x k => match k with
      | 0 => rfl
      | _ + 1 => rfl
    ⟨fun ⟨x, hx, h⟩ => ⟨x, hx, (sat_congr A φ (hc x)).1 ((sat_ren A φ (liftR σ) (consV v x)).1 h)⟩,
     fun ⟨x, hx, h⟩ => ⟨x, hx, (sat_ren A φ (liftR σ) (consV v x)).2 ((sat_congr A φ (hc x)).2 h)⟩⟩
  | .all φ, σ, v =>
    have hc : ∀ x k, consV v x (liftR σ k) = consV (fun k => v (σ k)) x k := fun x k => match k with
      | 0 => rfl
      | _ + 1 => rfl
    ⟨fun h x hx => (sat_congr A φ (hc x)).1 ((sat_ren A φ (liftR σ) (consV v x)).1 (h x hx)),
     fun h x hx => (sat_ren A φ (liftR σ) (consV v x)).2 ((sat_congr A φ (hc x)).2 (h x hx))⟩

/-- first-order definable predicates -/
def DefF (P : FStr → (Nat → Nat) → Prop) : Prop := ∃ φ : FFm, ∀ A v, Sat A v φ ↔ P A v

theorem defF_congr {P Q : FStr → (Nat → Nat) → Prop} (h : ∀ A v, P A v ↔ Q A v) (hP : DefF P) : DefF Q :=
  match hP with
  | ⟨φ, hφ⟩ => ⟨φ, fun A v => (hφ A v).trans (h A v)⟩

theorem defF_rel (i : Nat) (args : List Nat) : DefF (fun A v => A.rel i (lmapG v args) = true) :=
  ⟨.rel i args, fun _ _ => Iff.rfl⟩

theorem defF_eq (a b : Nat) : DefF (fun _ v => v a = v b) := ⟨.eq a b, fun _ _ => Iff.rfl⟩

theorem defF_true : DefF (fun _ _ => True) := ⟨.eq 0 0, fun _ _ => ⟨fun _ => trivial, fun _ => rfl⟩⟩

theorem defF_false : DefF (fun _ _ => False) :=
  ⟨.neg (.eq 0 0), fun _ _ => ⟨fun h => h rfl, fun h => h.elim⟩⟩

theorem defF_neg {P : FStr → (Nat → Nat) → Prop} (hP : DefF P) : DefF (fun A v => ¬ P A v) :=
  match hP with
  | ⟨φ, hφ⟩ => ⟨.neg φ, fun A v => ⟨fun h h' => h ((hφ A v).2 h'), fun h h' => h ((hφ A v).1 h')⟩⟩

theorem defF_and {P Q : FStr → (Nat → Nat) → Prop} (hP : DefF P) (hQ : DefF Q) : DefF (fun A v => P A v ∧ Q A v) :=
  match hP, hQ with
  | ⟨φ, hφ⟩, ⟨ψ, hψ⟩ => ⟨.conj φ ψ, fun A v => ⟨fun ⟨x, y⟩ => ⟨(hφ A v).1 x, (hψ A v).1 y⟩,
      fun ⟨x, y⟩ => ⟨(hφ A v).2 x, (hψ A v).2 y⟩⟩⟩

theorem defF_or {P Q : FStr → (Nat → Nat) → Prop} (hP : DefF P) (hQ : DefF Q) : DefF (fun A v => P A v ∨ Q A v) :=
  match hP, hQ with
  | ⟨φ, hφ⟩, ⟨ψ, hψ⟩ => ⟨.disj φ ψ, fun A v => ⟨fun h => h.elim (fun x => .inl ((hφ A v).1 x)) (fun y => .inr ((hψ A v).1 y)),
      fun h => h.elim (fun x => .inl ((hφ A v).2 x)) (fun y => .inr ((hψ A v).2 y))⟩⟩

theorem defF_ex {P : FStr → (Nat → Nat) → Prop} (hP : DefF P) :
    DefF (fun A v => ∃ x, x < A.n ∧ P A (consV v x)) :=
  match hP with
  | ⟨φ, hφ⟩ => ⟨.ex φ, fun A _ => ⟨fun ⟨x, hx, h⟩ => ⟨x, hx, (hφ A _).1 h⟩, fun ⟨x, hx, h⟩ => ⟨x, hx, (hφ A _).2 h⟩⟩⟩

theorem defF_all {P : FStr → (Nat → Nat) → Prop} (hP : DefF P) :
    DefF (fun A v => ∀ x, x < A.n → P A (consV v x)) :=
  match hP with
  | ⟨φ, hφ⟩ => ⟨.all φ, fun A _ => ⟨fun h x hx => (hφ A _).1 (h x hx), fun h x hx => (hφ A _).2 (h x hx)⟩⟩

theorem defF_ren (σ : Nat → Nat) {P : FStr → (Nat → Nat) → Prop} (hP : DefF P) :
    DefF (fun A v => P A (fun k => v (σ k))) :=
  match hP with
  | ⟨φ, hφ⟩ => ⟨renF σ φ, fun A v => (sat_ren A φ σ v).trans (hφ A _)⟩

theorem defF_imp {P Q : FStr → (Nat → Nat) → Prop} (hP : DefF P) (hQ : DefF Q) (Kc : CP.Classical') :
    DefF (fun A v => P A v → Q A v) :=
  defF_congr (fun A v => ⟨fun h hp => h.elim (fun hn => (hn hp).elim) (fun hq => hq),
    fun h => (Kc.lem (P A v)).elim (fun hp => .inr (h hp)) (fun hn => .inl hn)⟩) (defF_or (defF_neg hP) hQ)

end Fg

end Found

#print axioms Found.Fg.sat_ren
#print axioms Found.Fg.defF_ren
#print axioms Found.Fg.defF_imp
#print axioms Found.Fg.defF_congr
#print axioms Found.Fg.defF_rel
#print axioms Found.Fg.defF_eq
#print axioms Found.Fg.defF_true
#print axioms Found.Fg.defF_false
#print axioms Found.Fg.defF_neg
#print axioms Found.Fg.defF_and
#print axioms Found.Fg.defF_or
#print axioms Found.Fg.defF_ex
#print axioms Found.Fg.defF_all
