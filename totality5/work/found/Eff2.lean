/-
  T96b, the effective topos, part 2. found/Eff2 — the realizability tripos
  over a PCA:
  * predicates on a type Γ: families Γ → (sets of realizers);
  * entailment φ ⊢ ψ: one realizer turns, uniformly in γ, every realizer of
    φ γ into a realizer of ψ γ;
  * ⊢ is a preorder; ⊤, ∧ (pairs), ⇒ (realizers of implications are
    functions), ∃ and ∀ over a variable, reindexing — with their rules
    (introduction, elimination, currying, evaluation), each realized by an
    explicit combinator.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Eff1

namespace Found

namespace Eff

variable {P : PCA}

def ρ0 (P : PCA) : Nat → P.A := fun _ => P.k

/-- a closed term denotes a defined element -/
theorem val_ex (t : CT P) : ∃ f, Ev (ρ0 P) (lam t) f := lam_def _ t

/-- two-argument abstraction: defined on the first argument -/
theorem lam2 {ρ : Nat → P.A} {b : CT P} {f : P.A} (hf : Ev ρ (lam (lam b)) f) (a : P.A) :
    ∃ g, P.ap f a g ∧ Ev (ext ρ a) (lam b) g :=
  match lam_def (ext ρ a) b with
  | ⟨g, hg⟩ => ⟨g, lam_beta ρ (lam b) hf hg, hg⟩

/-! ## combinators -/

/-- λx y z. z x y -/
def pairT : CT P := lam (lam (lam (.ap (.ap (.v 0) (.v 2)) (.v 1))))

/-- c is the pair of a and b -/
def IsPair (c a b : P.A) : Prop := ∃ pr g, Ev (ρ0 P) pairT pr ∧ P.ap pr a g ∧ P.ap g b c

theorem pair_ex (a b : P.A) : ∃ c, IsPair c a b :=
  match val_ex (P := P) (lam (lam (.ap (.ap (.v 0) (.v 2)) (.v 1)))) with
  | ⟨pr, hpr⟩ => match lam2 hpr a with
    | ⟨g, hg, hgv⟩ => match lam_def (ext (ext (ρ0 P) a) b) (.ap (.ap (.v 0) (.v 2)) (.v 1)) with
      | ⟨c, hc⟩ => ⟨c, pr, g, hpr, hg, lam_beta _ _ hgv hc⟩

theorem pair_use {c a b : P.A} (h : IsPair c a b) {z p v : P.A} (h1 : P.ap z a p) (h2 : P.ap p b v) : P.ap c z v :=
  match h with
  | ⟨pr, g, hpr, hg, hc⟩ => by
    -- g = value of lam (lam body) at a, c = value of lam body at a, b
    match lam2 hpr a with
    | ⟨g', hg', hgv⟩ =>
      have e := P.det hg hg'
      subst e
      match lam2 hgv b with
      | ⟨c', hc', hcv⟩ =>
        have e2 := P.det hc hc'
        subst e2
        exact lam_beta _ _ hcv ⟨p, b, ⟨z, a, rfl, rfl, h1⟩, rfl, h2⟩

def p0T : CT P := lam (.ap (.v 0) kT)
def p1T : CT P := lam (.ap (.v 0) (.ap kT iT))

theorem i_law (ρ : Nat → P.A) {i : P.A} (hi : Ev ρ iT i) (a : P.A) : P.ap i a a :=
  match hi with
  | ⟨c, k', ⟨s', k'', es, ek, h1⟩, ek2, h2⟩ => by
    subst es; subst ek; subst ek2
    exact match k_def a with
    | ⟨_, hka⟩ => s_law h1 h2 hka hka (k_law hka)

theorem p0_law {p0 c a b : P.A} (hp : Ev (ρ0 P) p0T p0) (h : IsPair c a b) : P.ap p0 c a :=
  match k_def a with
  | ⟨_, hka⟩ => lam_beta _ _ hp ⟨c, P.k, rfl, rfl, pair_use h hka (k_law hka)⟩

theorem p1_law {p1 c a b : P.A} (hp : Ev (ρ0 P) p1T p1) (h : IsPair c a b) : P.ap p1 c b :=
  match lam_def (P := P) (ρ0 P) (.v 0) with
  | ⟨i, hi⟩ => match k_def i with
    | ⟨ki, hki⟩ => lam_beta _ _ hp ⟨c, ki, rfl, ⟨P.k, i, rfl, hi, hki⟩, pair_use h (k_law hki) (i_law _ hi b)⟩

/-! ## predicates and entailment -/

abbrev Pr (P : PCA) : Type := P.A → Prop

def Ent {Γ : Type} (φ ψ : Γ → Pr P) : Prop := ∃ r, ∀ γ a, φ γ a → ∃ b, P.ap r a b ∧ ψ γ b

theorem ent_refl {Γ : Type} (φ : Γ → Pr P) : Ent φ φ :=
  match lam_def (P := P) (ρ0 P) (.v 0) with
  | ⟨i, hi⟩ => ⟨i, fun _ a h => ⟨a, i_law _ hi a, h⟩⟩

theorem ent_trans {Γ : Type} {φ ψ χ : Γ → Pr P} (h1 : Ent φ ψ) (h2 : Ent ψ χ) : Ent φ χ :=
  match h1, h2 with
  | ⟨r1, h1⟩, ⟨r2, h2⟩ => match val_ex (P := P) (.ap (.c r2) (.ap (.c r1) (.v 0))) with
    | ⟨f, hf⟩ => ⟨f, fun γ a ha => match h1 γ a ha with
      | ⟨b, hb, hψ⟩ => match h2 γ b hψ with
        | ⟨c, hc, hχ⟩ => ⟨c, lam_beta _ _ hf ⟨r2, b, rfl, ⟨r1, a, rfl, rfl, hb⟩, hc⟩, hχ⟩⟩

/-- reindexing -/
theorem ent_re {Γ Δ : Type} (f : Δ → Γ) {φ ψ : Γ → Pr P} (h : Ent φ ψ) :
    Ent (fun d => φ (f d)) (fun d => ψ (f d)) :=
  match h with
  | ⟨r, hr⟩ => ⟨r, fun d a ha => hr (f d) a ha⟩

def topP {Γ : Type} : Γ → Pr P := fun _ _ => True

theorem top_intro {Γ : Type} (φ : Γ → Pr P) : Ent φ topP :=
  match lam_def (P := P) (ρ0 P) (.v 0) with
  | ⟨i, hi⟩ => ⟨i, fun _ a _ => ⟨a, i_law _ hi a, trivial⟩⟩

/-- conjunction: realized by pairs -/
def andP {Γ : Type} (φ ψ : Γ → Pr P) : Γ → Pr P := fun γ c => ∃ a b, IsPair c a b ∧ φ γ a ∧ ψ γ b

theorem and_l {Γ : Type} (φ ψ : Γ → Pr P) : Ent (andP φ ψ) φ :=
  match val_ex (P := P) (.ap (.v 0) kT) with
  | ⟨p0, hp⟩ => ⟨p0, fun _ _ ⟨a, _, hc, ha, _⟩ => ⟨a, p0_law hp hc, ha⟩⟩

theorem and_r {Γ : Type} (φ ψ : Γ → Pr P) : Ent (andP φ ψ) ψ :=
  match val_ex (P := P) (.ap (.v 0) (.ap kT iT)) with
  | ⟨p1, hp⟩ => ⟨p1, fun _ _ ⟨_, b, hc, _, hb⟩ => ⟨b, p1_law hp hc, hb⟩⟩

/-- the pair of two applications, inside a term -/
theorem pair_app {r1 r2 a x y pr : P.A} (hpr : Ev (ρ0 P) pairT pr) (h1 : P.ap r1 a x) (h2 : P.ap r2 a y) :
    ∃ c, IsPair c x y ∧
      Ev (ext (ρ0 P) a) (.ap (.ap (.c pr) (.ap (.c r1) (.v 0))) (.ap (.c r2) (.v 0))) c :=
  match lam2 hpr x with
  | ⟨g, hg, hgv⟩ => match lam_def (ext (ext (ρ0 P) x) y) (.ap (.ap (.v 0) (.v 2)) (.v 1)) with
    | ⟨c, hc⟩ =>
      have hgc : P.ap g y c := lam_beta _ _ hgv hc
      ⟨c, ⟨pr, g, hpr, hg, hgc⟩, g, y, ⟨pr, x, rfl, ⟨r1, a, rfl, rfl, h1⟩, hg⟩, ⟨r2, a, rfl, rfl, h2⟩, hgc⟩

theorem and_i {Γ : Type} {χ φ ψ : Γ → Pr P} (h1 : Ent χ φ) (h2 : Ent χ ψ) : Ent χ (andP φ ψ) :=
  match h1, h2, val_ex (P := P) (lam (lam (.ap (.ap (.v 0) (.v 2)) (.v 1)))) with
  | ⟨r1, h1⟩, ⟨r2, h2⟩, ⟨pr, hpr⟩ =>
    match val_ex (P := P) (.ap (.ap (.c pr) (.ap (.c r1) (.v 0))) (.ap (.c r2) (.v 0))) with
    | ⟨f, hf⟩ => ⟨f, fun γ a ha => match h1 γ a ha, h2 γ a ha with
      | ⟨x, hx, hφ⟩, ⟨y, hy, hψ⟩ => match pair_app hpr hx hy with
        | ⟨c, hc, hev⟩ => ⟨c, lam_beta _ _ hf hev, x, y, hc, hφ, hψ⟩⟩

/-- implication: realized by functions -/
def impP {Γ : Type} (φ ψ : Γ → Pr P) : Γ → Pr P := fun γ f => ∀ a, φ γ a → ∃ b, P.ap f a b ∧ ψ γ b

theorem curry {Γ : Type} {χ φ ψ : Γ → Pr P} (h : Ent (andP χ φ) ψ) : Ent χ (impP φ ψ) :=
  match h, val_ex (P := P) (lam (lam (.ap (.ap (.v 0) (.v 2)) (.v 1)))) with
  | ⟨r, hr⟩, ⟨pr, hpr⟩ =>
    match val_ex (P := P) (lam (.ap (.c r) (.ap (.ap (.c pr) (.v 1)) (.v 0)))) with
    | ⟨f, hf⟩ => ⟨f, fun γ x hx => match lam2 hf x with
      | ⟨g, hg, hgv⟩ => ⟨g, hg, fun a ha => match pair_ex x a with
        | ⟨c, hc⟩ => match hr γ c ⟨x, a, hc, hx, ha⟩ with
          | ⟨b, hb, hψ⟩ => match hc with
            | ⟨_, g', hpr', hg', hc'⟩ =>
              ⟨b, lam_beta _ _ hgv ⟨r, c, rfl, ⟨g', a, ⟨pr, x, rfl, rfl, (ev_det _ _ hpr' hpr) ▸ hg'⟩, rfl, hc'⟩, hb⟩, hψ⟩⟩⟩

theorem eval_ent {Γ : Type} (φ ψ : Γ → Pr P) : Ent (andP (impP φ ψ) φ) ψ :=
  match val_ex (P := P) (.ap (.v 0) kT), val_ex (P := P) (.ap (.v 0) (.ap kT iT)) with
  | ⟨p0, hp0⟩, ⟨p1, hp1⟩ =>
    match val_ex (P := P) (.ap (.ap (.c p0) (.v 0)) (.ap (.c p1) (.v 0))) with
    | ⟨f, hf⟩ => ⟨f, fun _ c ⟨g, a, hc, hg, ha⟩ => match hg a ha with
      | ⟨b, hb, hψ⟩ => ⟨b, lam_beta _ _ hf ⟨g, a, ⟨p0, c, rfl, rfl, p0_law hp0 hc⟩, ⟨p1, c, rfl, rfl, p1_law hp1 hc⟩, hb⟩, hψ⟩⟩

/-! ## quantifiers -/

def exP {Γ Y : Type} (φ : Γ × Y → Pr P) : Γ → Pr P := fun γ a => ∃ y, φ (γ, y) a
theorem ex_intro {Γ Y : Type} {ψ : Γ → Pr P} {φ : Γ × Y → Pr P} (t : Γ → Y) (h : Ent ψ (fun γ => φ (γ, t γ))) :
    Ent ψ (exP φ) :=
  match h with
  | ⟨r, hr⟩ => ⟨r, fun γ a ha => match hr γ a ha with | ⟨b, hb, h'⟩ => ⟨b, hb, t γ, h'⟩⟩

theorem ex_elim {Γ Y : Type} {ψ : Γ → Pr P} {φ : Γ × Y → Pr P} (h : Ent φ (fun p => ψ p.1)) : Ent (exP φ) ψ :=
  match h with
  | ⟨r, hr⟩ => ⟨r, fun γ a ⟨y, hy⟩ => hr (γ, y) a hy⟩

/-- universal quantifier: realizers are thunks (applied to k they realize every instance) -/
def allP {Γ Y : Type} (φ : Γ × Y → Pr P) : Γ → Pr P := fun γ a => ∀ y, ∃ b, P.ap a P.k b ∧ φ (γ, y) b

theorem all_intro {Γ Y : Type} {ψ : Γ → Pr P} {φ : Γ × Y → Pr P} (h : Ent (fun p => ψ p.1) φ) : Ent ψ (allP φ) :=
  match h with
  | ⟨r, hr⟩ => match val_ex (P := P) (lam (.ap (.c r) (.v 1))) with
    | ⟨f, hf⟩ => ⟨f, fun γ a ha => match lam2 hf a with
      | ⟨g, hg, hgv⟩ => ⟨g, hg, fun y => match hr (γ, y) a ha with
        | ⟨b, hb, hφ⟩ => ⟨b, lam_beta _ _ hgv ⟨r, a, rfl, rfl, hb⟩, hφ⟩⟩⟩

theorem all_elim {Γ Y : Type} (φ : Γ × Y → Pr P) (t : Γ → Y) : Ent (allP φ) (fun γ => φ (γ, t γ)) :=
  match val_ex (P := P) (.ap (.v 0) kT) with
  | ⟨f, hf⟩ => ⟨f, fun γ a ha => match ha (t γ) with
    | ⟨b, hb, hφ⟩ => ⟨b, lam_beta _ _ hf ⟨a, P.k, rfl, rfl, hb⟩, hφ⟩⟩

end Eff

end Found

#print axioms Found.Eff.lam2
#print axioms Found.Eff.pair_ex
#print axioms Found.Eff.pair_use
#print axioms Found.Eff.p0_law
#print axioms Found.Eff.p1_law
#print axioms Found.Eff.ent_refl
#print axioms Found.Eff.ent_trans
#print axioms Found.Eff.ent_re
#print axioms Found.Eff.top_intro
#print axioms Found.Eff.and_l
#print axioms Found.Eff.and_r
#print axioms Found.Eff.and_i
#print axioms Found.Eff.curry
#print axioms Found.Eff.eval_ent
#print axioms Found.Eff.ex_intro
#print axioms Found.Eff.ex_elim
#print axioms Found.Eff.all_intro
#print axioms Found.Eff.all_elim
#print axioms Found.Eff.val_ex
#print axioms Found.Eff.i_law
#print axioms Found.Eff.pair_app
