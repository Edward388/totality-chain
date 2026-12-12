/-
  T187. found/HAomega — higher-type arithmetic HAω and Gödel's T as a point:
  finite types over ℕ (the core's function space on the NNO), intrinsically
  typed terms with 0, S and the recursor, evaluated in the standard model
  (types ↦ Lean types).
  * Every T-term denotes (totality of Gödel's T in the standard model).
  * The recursor equations hold: R a f 0 = a, R a f (S n) = f n (R a f n).
  * Primitive recursion (T81) is the first-order part; Dialectica (T180)
    interprets HA in T (cited line).

  Lean 4 core only, hand-written proofs, no axioms.
-/

namespace Found

namespace GodelT

inductive Ty where
  | nat : Ty
  | arr : Ty → Ty → Ty

def den : Ty → Type
  | .nat => Nat
  | .arr a b => den a → den b

inductive Var : List Ty → Ty → Type where
  | z {Γ a} : Var (a :: Γ) a
  | s {Γ a b} : Var Γ a → Var (b :: Γ) a

inductive Tm : List Ty → Ty → Type where
  | var {Γ a} : Var Γ a → Tm Γ a
  | lam {Γ a b} : Tm (a :: Γ) b → Tm Γ (.arr a b)
  | app {Γ a b} : Tm Γ (.arr a b) → Tm Γ a → Tm Γ b
  | zero {Γ} : Tm Γ .nat
  | succ {Γ} : Tm Γ (.arr .nat .nat)
  | recT {Γ a} : Tm Γ a → Tm Γ (.arr .nat (.arr a a)) → Tm Γ (.arr .nat a)

def Env : List Ty → Type
  | [] => Unit
  | a :: Γ => den a × Env Γ

def look : {Γ : List Ty} → {a : Ty} → Var Γ a → Env Γ → den a
  | _ :: _, _, .z, ρ => ρ.1
  | _ :: _, _, .s v, ρ => look v ρ.2

def recF {A : Type} (a : A) (f : Nat → A → A) : Nat → A
  | 0 => a
  | n + 1 => f n (recF a f n)

def eval : {Γ : List Ty} → {a : Ty} → Tm Γ a → Env Γ → den a
  | _, _, .var v, ρ => look v ρ
  | _, _, .lam t, ρ => fun x => eval t (x, ρ)
  | _, _, .app t u, ρ => (eval t ρ) (eval u ρ)
  | _, _, .zero, _ => (0 : Nat)
  | _, _, .succ, _ => fun (n : Nat) => n + 1
  | _, _, .recT a f, ρ => recF (eval a ρ) (eval f ρ)

theorem rec_zero {Γ : List Ty} {a : Ty} (x : Tm Γ a) (f : Tm Γ (.arr .nat (.arr a a))) (ρ : Env Γ) :
    eval (.app (.recT x f) .zero) ρ = eval x ρ := rfl

theorem rec_succ {Γ : List Ty} {a : Ty} (x : Tm Γ a) (f : Tm Γ (.arr .nat (.arr a a))) (n : Tm Γ .nat) (ρ : Env Γ) :
    eval (.app (.recT x f) (.app .succ n)) ρ = eval f ρ (eval n ρ) (eval (.app (.recT x f) n) ρ) := rfl

/-- addition in T: add = λm. R m (λ_ r. S r) — denotes + -/
def addT : Tm [] (.arr .nat (.arr .nat .nat)) :=
  .lam (.recT (.var .z) (.lam (.lam (.app .succ (.var .z)))))

theorem addT_correct (m : Nat) : ∀ n : Nat, (eval addT () m n : Nat) = m + n
  | 0 => rfl
  | n + 1 => congrArg (fun k : Nat => k + 1) (addT_correct m n)

end GodelT

end Found

#print axioms Found.GodelT.rec_zero
#print axioms Found.GodelT.rec_succ
#print axioms Found.GodelT.addT_correct
