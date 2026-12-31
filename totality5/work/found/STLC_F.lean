/-
  T79. found/STLC_F — normalization for the simply typed λ-calculus as a
  point (the λ coordinate with a type parameter):
  * intrinsically typed terms over contexts (List Ty), a semantic domain by
    structural recursion on types (Sem ι = neutral-code generators,
    Sem (A→B) = Sem A → Sem B), evaluation, and reify/reflect with de Bruijn
    levels: normalization by evaluation, total by construction.
  * Tait-style logical predicate (Good): reflect sends neutrals to Good
    values, reify sends Good values to β-normal forms; every closed term's
    output is in normal form (IsNf).
  Strong normalization by Tait reducibility and System F (Girard's
  candidates, impredicative) are cited — OPEN_LEMMAS T79a.

  Lean 4 core only, hand-written proofs, no axioms.
-/

namespace Found

namespace NbE

inductive Ty where
  | base : Ty
  | arr : Ty → Ty → Ty

inductive Var : List Ty → Ty → Type where
  | zero {Γ A} : Var (A :: Γ) A
  | succ {Γ A B} : Var Γ A → Var (B :: Γ) A

inductive Tm : List Ty → Ty → Type where
  | var {Γ A} : Var Γ A → Tm Γ A
  | lam {Γ A B} : Tm (A :: Γ) B → Tm Γ (.arr A B)
  | app {Γ A B} : Tm Γ (.arr A B) → Tm Γ A → Tm Γ B

inductive Raw where
  | var : Nat → Raw
  | lam : Raw → Raw
  | app : Raw → Raw → Raw

mutual
  inductive IsNf : Raw → Prop where
    | lam {b} : IsNf b → IsNf (.lam b)
    | ne {t} : IsNe t → IsNf t
  inductive IsNe : Raw → Prop where
    | var (n) : IsNe (.var n)
    | app {f a} : IsNe f → IsNf a → IsNe (.app f a)
end

def Sem : Ty → Type
  | .base => Nat → Raw
  | .arr A B => Sem A → Sem B

/-- reflect (neutral generator → value) and reify (value → normal code), at depth -/
def rr : (A : Ty) → ((Nat → Raw) → Sem A) × (Sem A → Nat → Raw)
  | .base => (fun ne => ne, fun f n => f n)
  | .arr A B => (fun ne a => (rr B).1 (fun n => .app (ne n) ((rr A).2 a n)),
                 fun f n => .lam ((rr B).2 (f ((rr A).1 (fun m => .var (m - n - 1)))) (n + 1)))

def Good : (A : Ty) → Sem A → Prop
  | .base, f => ∀ n, IsNe (f n)
  | .arr A B, g => ∀ a, Good A a → Good B (g a)

theorem rr_good : (A : Ty) →
    (∀ ne : Nat → Raw, (∀ n, IsNe (ne n)) → Good A ((rr A).1 ne)) ∧
    (∀ a : Sem A, Good A a → ∀ n, IsNf ((rr A).2 a n))
  | .base => ⟨fun _ h => h, fun _ h n => .ne (h n)⟩
  | .arr A B =>
    ⟨fun _ h a ga => (rr_good B).1 _ (fun n => .app (h n) ((rr_good A).2 a ga n)),
     fun _ gf n => .lam ((rr_good B).2 _ (gf _ ((rr_good A).1 _ (fun _ => .var _))) (n + 1))⟩

inductive Env : List Ty → Type where
  | nil : Env []
  | cons {Γ A} : Sem A → Env Γ → Env (A :: Γ)

def lookup : {Γ : List Ty} → {A : Ty} → Var Γ A → Env Γ → Sem A
  | _, _, .zero, .cons a _ => a
  | _, _, .succ x, .cons _ ρ => lookup x ρ

def eval : {Γ : List Ty} → {A : Ty} → Tm Γ A → Env Γ → Sem A
  | _, _, .var x, ρ => lookup x ρ
  | _, _, .lam b, ρ => fun a => eval b (.cons a ρ)
  | _, _, .app f a, ρ => eval f ρ (eval a ρ)

def GoodEnv : {Γ : List Ty} → Env Γ → Prop
  | _, .nil => True
  | _, .cons (A := A) a ρ => Good A a ∧ GoodEnv ρ

theorem lookup_good : {Γ : List Ty} → {A : Ty} → (x : Var Γ A) → (ρ : Env Γ) → GoodEnv ρ → Good A (lookup x ρ)
  | _, _, .zero, .cons _ _, h => h.1
  | _, _, .succ x, .cons _ ρ, h => lookup_good x ρ h.2

theorem eval_good : {Γ : List Ty} → {A : Ty} → (t : Tm Γ A) → (ρ : Env Γ) → GoodEnv ρ → Good A (eval t ρ)
  | _, _, .var x, ρ, h => lookup_good x ρ h
  | _, _, .lam b, ρ, h => fun a ga => eval_good b (.cons a ρ) ⟨ga, h⟩
  | _, _, .app f a, ρ, h => eval_good f ρ h _ (eval_good a ρ h)

def nf {A : Ty} (t : Tm [] A) : Raw := (rr A).2 (eval t .nil) 0

/-- every closed simply typed term normalizes to a β-normal form -/
theorem nf_normal {A : Ty} (t : Tm [] A) : IsNf (nf t) :=
  (rr_good A).2 _ (eval_good t .nil trivial) 0

/-- example: (λx.x) (λy.y) at ι→ι normalizes to λ 0 -/
def idI : Tm [] (.arr .base .base) := .lam (.var .zero)
theorem ex_nf : nf (.app (.lam (B := .arr .base .base) (.var .zero)) idI) = .lam (.var 0) := rfl

end NbE

end Found

#print axioms Found.NbE.rr_good
#print axioms Found.NbE.eval_good
#print axioms Found.NbE.nf_normal
#print axioms Found.NbE.ex_nf
#print axioms Found.NbE.lookup_good
