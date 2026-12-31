/-
  T90. found/KP — Kripke–Platek as a point: the Δ₀ fragment of the IZF point.

  * Δ₀ formulas over V with variables (de Bruijn environment), bounded
    quantifiers ∀y∈x, ∃y∈x, ∈ and ≈ atoms.
  * Every Δ₀ formula respects ≈ in its free variables (needed for
    separation), proved once by recursion on formulas.
  * Δ₀-separation is the instance of T88's separation (not re-proved);
    Δ₀-collection is T88's Σ-collection restricted; ∈-induction (T109).
  So KP ⊂ CZF ⊂ IZF (as conditions on which formulas may be used), the
  known inclusion lines of the map.

  Lean 4 core only, hand-written proofs, no axioms.
  CIC dependence: ≈ on V is Prop-valued (T109).
-/
import found.IZF


universe u

namespace Found

namespace KP

open WF

inductive D0 where
  | mem : Nat → Nat → D0
  | eq : Nat → Nat → D0
  | bot : D0
  | and : D0 → D0 → D0
  | or : D0 → D0 → D0
  | imp : D0 → D0 → D0
  | ball : Nat → D0 → D0      -- ∀ y ∈ x_n, φ  (y = variable 0 inside)
  | bex : Nat → D0 → D0       -- ∃ y ∈ x_n, φ

def cons (x : V.{u}) (ρ : Nat → V.{u}) : Nat → V.{u}
  | 0 => x
  | n + 1 => ρ n

def sat : D0 → (Nat → V.{u}) → Prop
  | .mem i j, ρ => Mem (ρ i) (ρ j)
  | .eq i j, ρ => Eq' (ρ i) (ρ j)
  | .bot, _ => False
  | .and a b, ρ => sat a ρ ∧ sat b ρ
  | .or a b, ρ => sat a ρ ∨ sat b ρ
  | .imp a b, ρ => sat a ρ → sat b ρ
  | .ball n a, ρ => ∀ j : (ρ n).I, sat a (cons ((ρ n).f j) ρ)
  | .bex n a, ρ => ∃ j : (ρ n).I, sat a (cons ((ρ n).f j) ρ)

def EnvEq (ρ σ : Nat → V.{u}) : Prop := ∀ n, Eq' (ρ n) (σ n)

theorem envEq_cons {ρ σ : Nat → V.{u}} (h : EnvEq ρ σ) {x y : V.{u}} (e : Eq' x y) : EnvEq (cons x ρ) (cons y σ)
  | 0 => e
  | _ + 1 => h _

theorem envEq_symm {ρ σ : Nat → V.{u}} (h : EnvEq ρ σ) : EnvEq σ ρ := fun n => eq_symm _ _ (h n)

theorem ball_tr : {x y : V.{u}} → Eq' x y → (P Q : V.{u} → Prop) → (∀ u v, Eq' u v → P u → Q v) →
    (∀ j : x.I, P (x.f j)) → ∀ k : y.I, Q (y.f k)
  | .sup _ _, .sup _ _, ⟨_, e2⟩, _, _, t, h, k => match e2 k with | ⟨j, e⟩ => t _ _ e (h j)

theorem bex_tr : {x y : V.{u}} → Eq' x y → (P Q : V.{u} → Prop) → (∀ u v, Eq' u v → P u → Q v) →
    (∃ j : x.I, P (x.f j)) → ∃ k : y.I, Q (y.f k)
  | .sup _ _, .sup _ _, ⟨e1, _⟩, _, _, t, ⟨j, h⟩ => match e1 j with | ⟨k, e⟩ => ⟨k, t _ _ e h⟩

/-- Δ₀ formulas respect ≈ -/
theorem sat_resp : (φ : D0) → ∀ {ρ σ : Nat → V.{u}}, EnvEq ρ σ → sat φ ρ → sat φ σ
  | .mem i j, _, _, h, m => mem_resp_right (mem_resp_left (h i) m) (h j)
  | .eq i j, _, _, h, e => eq_trans _ _ _ (eq_symm _ _ (h i)) (eq_trans _ _ _ e (h j))
  | .bot, _, _, _, x => x
  | .and a b, _, _, h, x => ⟨sat_resp a h x.1, sat_resp b h x.2⟩
  | .or a b, _, _, h, x => x.elim (fun y => Or.inl (sat_resp a h y)) (fun y => Or.inr (sat_resp b h y))
  | .imp a b, _, _, h, x => fun y => sat_resp b h (x (sat_resp a (envEq_symm h) y))
  | .ball n a, ρ, σ, h, x =>
      ball_tr (h n) (fun u => sat a (cons u ρ)) (fun v => sat a (cons v σ))
        (fun _ _ e => sat_resp a (envEq_cons h e)) x
  | .bex n a, ρ, σ, h, x =>
      bex_tr (h n) (fun u => sat a (cons u ρ)) (fun v => sat a (cons v σ))
        (fun _ _ e => sat_resp a (envEq_cons h e)) x

/-- Δ₀-separation: the instance of T88's separation -/
theorem d0_separation (φ : D0) (ρ : Nat → V.{u}) (a x : V.{u}) :
    Mem x (IZF.sep a (fun y => sat φ (cons y ρ))) ↔ Mem x a ∧ sat φ (cons x ρ) :=
  IZF.sep_spec a _ (fun _ _ e h => sat_resp φ (envEq_cons (fun _ => eq_refl _) e) h) x

end KP

end Found

#print axioms Found.KP.sat_resp
#print axioms Found.KP.d0_separation
#print axioms Found.KP.envEq_cons
#print axioms Found.KP.envEq_symm
#print axioms Found.KP.ball_tr
#print axioms Found.KP.bex_tr
