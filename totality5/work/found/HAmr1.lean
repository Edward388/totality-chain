/-
  T180/T187 line HA → T, part 1. found/HAmr1 — Gödel's T in combinatory
  form: finite types over ℕ with products, closed terms built from
  K, S, 0, succ, the recursor R, pairing and projections by application,
  evaluated in the standard model (each constant's equations hold by
  definition).  Open terms with constants and bracket abstraction
  ([x]M) N = M[x := N] (semantically) make λ-notation available while all
  realizers stay closed combinator terms.

  Lean 4 core only, hand-written proofs, no axioms.
-/

namespace Found

namespace MR

inductive Ty where
  | nat : Ty
  | arr : Ty → Ty → Ty
  | prod : Ty → Ty → Ty

@[reducible] def den : Ty → Type
  | .nat => Nat
  | .arr a b => den a → den b
  | .prod a b => den a × den b

def recN {A : Type} (z : A) (s : Nat → A → A) : Nat → A
  | 0 => z
  | n + 1 => s n (recN z s n)

/-- closed combinator terms of Gödel's T -/
inductive CT : Ty → Type where
  | K {a b} : CT (.arr a (.arr b a))
  | S {a b c} : CT (.arr (.arr a (.arr b c)) (.arr (.arr a b) (.arr a c)))
  | zero : CT .nat
  | succ : CT (.arr .nat .nat)
  | R {a} : CT (.arr a (.arr (.arr .nat (.arr a a)) (.arr .nat a)))
  | pair {a b} : CT (.arr a (.arr b (.prod a b)))
  | fst {a b} : CT (.arr (.prod a b) a)
  | snd {a b} : CT (.arr (.prod a b) b)
  | app {a b} : CT (.arr a b) → CT a → CT b

def ev : {a : Ty} → CT a → den a
  | _, .K => fun x _ => x
  | _, .S => fun f g x => f x (g x)
  | _, .zero => (0 : Nat)
  | _, .succ => fun (n : Nat) => n + 1
  | _, .R => fun z s n => recN z s n
  | _, .pair => fun x y => (x, y)
  | _, .fst => fun p => p.1
  | _, .snd => fun p => p.2
  | _, .app f x => ev f (ev x)

/-! ## open terms and bracket abstraction -/

inductive Var : List Ty → Ty → Type where
  | z {Γ a} : Var (a :: Γ) a
  | s {Γ a b} : Var Γ a → Var (b :: Γ) a

/-- open terms: variables, closed constants, application -/
inductive OT (Γ : List Ty) : Ty → Type where
  | var {a} : Var Γ a → OT Γ a
  | cst {a} : CT a → OT Γ a
  | app {a b} : OT Γ (.arr a b) → OT Γ a → OT Γ b

@[reducible] def Env : List Ty → Type
  | [] => Unit
  | a :: Γ => den a × Env Γ

def look : {Γ : List Ty} → {a : Ty} → Var Γ a → Env Γ → den a
  | _ :: _, _, .z, ρ => ρ.1
  | _ :: _, _, .s v, ρ => look v ρ.2

def oev {Γ : List Ty} (ρ : Env Γ) : {a : Ty} → OT Γ a → den a
  | _, .var v => look v ρ
  | _, .cst c => ev c
  | _, .app f x => oev ρ f (oev ρ x)

def I' {a : Ty} : CT (.arr a a) := .app (.app .S .K) (.K (b := .arr a a))

/-- bracket abstraction of the first variable -/
def abs {Γ : List Ty} {a : Ty} : {b : Ty} → OT (a :: Γ) b → OT Γ (.arr a b)
  | _, .var .z => .cst I'
  | _, .var (.s v) => .app (.cst .K) (.var v)
  | _, .cst c => .app (.cst .K) (.cst c)
  | _, .app f x => .app (.app (.cst .S) (abs f)) (abs x)

/-- combinatory completeness -/
theorem abs_spec {Γ : List Ty} {a : Ty} : {b : Ty} → (M : OT (a :: Γ) b) → (ρ : Env Γ) → (x : den a) →
    oev ρ (abs M) x = oev (Γ := a :: Γ) (x, ρ) M
  | _, .var .z, _, _ => rfl
  | _, .var (.s _), _, _ => rfl
  | _, .cst _, _, _ => rfl
  | _, .app f y, ρ, x => by
    show oev ρ (abs f) x (oev ρ (abs y) x) = oev (Γ := a :: Γ) (x, ρ) f (oev (Γ := a :: Γ) (x, ρ) y)
    rw [abs_spec f ρ x, abs_spec y ρ x]

/-- closing an open term of one variable -/
def lam1 {a b : Ty} (M : OT [a] b) : CT (.arr a b) := match abs M with
  | t => close t
where
  close : {c : Ty} → OT [] c → CT c
    | _, .cst c => c
    | _, .app f x => .app (close f) (close x)

theorem close_spec : {c : Ty} → (t : OT [] c) → ev (lam1.close t) = oev (Γ := []) () t
  | _, .cst _ => rfl
  | _, .app f x => by
    show ev (lam1.close f) (ev (lam1.close x)) = oev (Γ := []) () f (oev (Γ := []) () x)
    rw [close_spec f, close_spec x]

theorem lam1_spec {a b : Ty} (M : OT [a] b) (x : den a) : ev (lam1 M) x = oev (Γ := [a]) (x, ()) M := by
  show ev (lam1.close (abs M)) x = _
  rw [close_spec]
  exact abs_spec M () x

end MR

end Found

#print axioms Found.MR.abs_spec
#print axioms Found.MR.close_spec
#print axioms Found.MR.lam1_spec
