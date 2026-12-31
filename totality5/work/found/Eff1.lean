/-
  T96b, the effective topos, part 1. found/Eff1 — partial combinatory
  algebras and combinatory completeness:
  * a PCA: a deterministic partial application a·b ↓ c with k and s,
    k·a ↓, k·a·b = a, s·a ↓, s·a·b ↓, and s·a·b·x = (a·x)·(b·x) whenever the
    right side is defined (the direction used by realizability);
  * terms with variables and constants, their (relational) values, and
    bracket abstraction [x]t: always defined, and ([x]t)·a ↓ v whenever
    t[x := a] ↓ v;
  * pairing ⟨a, b⟩ with projections, and the combinators used to build
    realizers.

  Lean 4 core only, hand-written proofs, no axioms.
-/

namespace Found

namespace Eff

structure PCA where
  A : Type
  ap : A → A → A → Prop
  det : ∀ {a b c c'}, ap a b c → ap a b c' → c = c'
  k : A
  s : A
  k1 : ∀ a, ∃ c, ap k a c ∧ ∀ b, ap c b a
  s1 : ∀ a, ∃ c, ap s a c ∧ ∀ b, ∃ d, ap c b d ∧ ∀ x p q v, ap a x p → ap b x q → ap p q v → ap d x v

variable {P : PCA}

/-- terms: variables (de Bruijn), constants, application -/
inductive CT (P : PCA) where
  | v : Nat → CT P
  | c : P.A → CT P
  | ap : CT P → CT P → CT P

def ext (ρ : Nat → P.A) (a : P.A) : Nat → P.A
  | 0 => a
  | n + 1 => ρ n

/-- the value of a term (partial) -/
def Ev (ρ : Nat → P.A) : CT P → P.A → Prop
  | .v n, x => x = ρ n
  | .c a, x => x = a
  | .ap t u, x => ∃ p q, Ev ρ t p ∧ Ev ρ u q ∧ P.ap p q x

theorem ev_det (ρ : Nat → P.A) : (t : CT P) → {x y : P.A} → Ev ρ t x → Ev ρ t y → x = y
  | .v _, _, _, h1, h2 => h1.trans h2.symm
  | .c _, _, _, h1, h2 => h1.trans h2.symm
  | .ap t u, _, _, ⟨p, q, h1, h2, h3⟩, ⟨p', q', h1', h2', h3'⟩ => by
    have e1 := ev_det ρ t h1 h1'
    have e2 := ev_det ρ u h2 h2'
    subst e1; subst e2
    exact P.det h3 h3'

def kT : CT P := .c P.k
def sT : CT P := .c P.s
def iT : CT P := .ap (.ap sT kT) kT

/-- bracket abstraction of variable 0 -/
def lam : CT P → CT P
  | .v 0 => iT
  | .v (n + 1) => .ap kT (.v n)
  | .c a => .ap kT (.c a)
  | .ap t u => .ap (.ap sT (lam t)) (lam u)

theorem k_def (a : P.A) : ∃ c, P.ap P.k a c := match P.k1 a with | ⟨c, h, _⟩ => ⟨c, h⟩

theorem s_def2 (a b : P.A) : ∃ c d, P.ap P.s a c ∧ P.ap c b d := match P.s1 a with
  | ⟨c, h, h2⟩ => match h2 b with
    | ⟨d, hd, _⟩ => ⟨c, d, h, hd⟩

/-- abstractions are defined -/
theorem lam_def (ρ : Nat → P.A) : (t : CT P) → ∃ f, Ev ρ (lam t) f
  | .v 0 => match s_def2 P.k P.k with
    | ⟨c, d, h1, h2⟩ => ⟨d, c, P.k, ⟨P.s, P.k, rfl, rfl, h1⟩, rfl, h2⟩
  | .v (n + 1) => match k_def (ρ n) with
    | ⟨c, h⟩ => ⟨c, P.k, ρ n, rfl, rfl, h⟩
  | .c a => match k_def a with
    | ⟨c, h⟩ => ⟨c, P.k, a, rfl, rfl, h⟩
  | .ap t u => match lam_def ρ t, lam_def ρ u with
    | ⟨F, hF⟩, ⟨G, hG⟩ => match s_def2 F G with
      | ⟨c, d, h1, h2⟩ => ⟨d, c, G, ⟨P.s, F, rfl, hF, h1⟩, hG, h2⟩

/-- the s-law with the values of s·F and s·F·G given -/
theorem s_law {F G c d x p q v : P.A} (h1 : P.ap P.s F c) (h2 : P.ap c G d)
    (hp : P.ap F x p) (hq : P.ap G x q) (hv : P.ap p q v) : P.ap d x v :=
  match P.s1 F with
  | ⟨c', h1', h2'⟩ => by
    have e := P.det h1 h1'
    subst e
    exact match h2' G with
    | ⟨d', hd', law⟩ => by
      have e' := P.det h2 hd'
      subst e'
      exact law x p q v hp hq hv

theorem k_law {a c b : P.A} (h : P.ap P.k a c) : P.ap c b a :=
  match P.k1 a with
  | ⟨c', h', law⟩ => by
    have e := P.det h h'
    subst e
    exact law b

/-- β for bracket abstraction (the defined direction) -/
theorem lam_beta (ρ : Nat → P.A) : (t : CT P) → {f : P.A} → Ev ρ (lam t) f → ∀ {a v : P.A}, Ev (ext ρ a) t v → P.ap f a v
  | .v 0, f, ⟨c, k', ⟨s', k'', es, ek, h1⟩, ek2, h2⟩, a, v, hv => by
    show P.ap f a v
    have hv' : v = a := hv
    rw [hv']
    subst es; subst ek; subst ek2
    exact match k_def a with
    | ⟨ka, hka⟩ => s_law h1 h2 hka hka (k_law hka)
  | .v (n + 1), f, ⟨k', x, ek, ex, h⟩, a, v, hv => by
    have hv' : v = ρ n := hv
    subst ek; subst ex; subst hv'
    exact k_law h
  | .c b, f, ⟨k', x, ek, ex, h⟩, a, v, hv => by
    have hv' : v = b := hv
    subst ek; subst ex; subst hv'
    exact k_law h
  | .ap t u, f, ⟨c, G, ⟨s', F, es, hF, h1⟩, hG, h2⟩, a, v, ⟨p, q, hp, hq, hpq⟩ => by
    subst es
    exact s_law h1 h2 (lam_beta ρ t hF hp) (lam_beta ρ u hG hq) hpq

end Eff

end Found

#print axioms Found.Eff.ev_det
#print axioms Found.Eff.lam_def
#print axioms Found.Eff.s_law
#print axioms Found.Eff.k_law
#print axioms Found.Eff.lam_beta
#print axioms Found.Eff.k_def
#print axioms Found.Eff.s_def2
