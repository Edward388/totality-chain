/-
  T74. found/ND — natural deduction for →, ∧ and its normalization.

  * Derivations are intrinsically typed terms (de Bruijn): `Tm Γ A`.
  * Normal derivations: `Nf` (introductions) over `Ne` (eliminations on a
    hypothesis); only atoms are switched from Ne to Nf (η-long).
  * Normalization by evaluation into the Kripke model of contexts and
    order-preserving embeddings (the presheaf topos over contexts):
    every derivation has a normal derivation of the same formula.
    Everything is structural recursion: no termination_by, no axioms.
  * Consequences: no normal (hence no) closed derivation of an atom
    (consistency), and normal closed derivations end in an introduction.

  Lean 4 core only, hand-written proofs, no axioms.
-/

namespace Found

namespace ND

inductive Ty where
  | base : Nat → Ty
  | arr : Ty → Ty → Ty
  | prod : Ty → Ty → Ty

inductive Var : List Ty → Ty → Type where
  | z {Γ A} : Var (A :: Γ) A
  | s {Γ A B} : Var Γ A → Var (B :: Γ) A

inductive Tm : List Ty → Ty → Type where
  | var {Γ A} : Var Γ A → Tm Γ A
  | lam {Γ A B} : Tm (A :: Γ) B → Tm Γ (.arr A B)
  | app {Γ A B} : Tm Γ (.arr A B) → Tm Γ A → Tm Γ B
  | pair {Γ A B} : Tm Γ A → Tm Γ B → Tm Γ (.prod A B)
  | fst {Γ A B} : Tm Γ (.prod A B) → Tm Γ A
  | snd {Γ A B} : Tm Γ (.prod A B) → Tm Γ B

mutual
inductive Ne : List Ty → Ty → Type where
  | var {Γ A} : Var Γ A → Ne Γ A
  | app {Γ A B} : Ne Γ (.arr A B) → Nf Γ A → Ne Γ B
  | fst {Γ A B} : Ne Γ (.prod A B) → Ne Γ A
  | snd {Γ A B} : Ne Γ (.prod A B) → Ne Γ B
inductive Nf : List Ty → Ty → Type where
  | ne {Γ n} : Ne Γ (.base n) → Nf Γ (.base n)
  | lam {Γ A B} : Nf (A :: Γ) B → Nf Γ (.arr A B)
  | pair {Γ A B} : Nf Γ A → Nf Γ B → Nf Γ (.prod A B)
end

/-! ## Order-preserving embeddings (weakenings) -/

inductive Wk : List Ty → List Ty → Type where
  | nil : Wk [] []
  | skip {Γ Δ A} : Wk Γ Δ → Wk (A :: Γ) Δ
  | keep {Γ Δ A} : Wk Γ Δ → Wk (A :: Γ) (A :: Δ)

def Wk.id : (Γ : List Ty) → Wk Γ Γ
  | [] => .nil
  | _ :: Γ => .keep (Wk.id Γ)

def Wk.comp {Γ Δ Θ : List Ty} : Wk Θ Δ → Wk Δ Γ → Wk Θ Γ
  | .nil, w => w
  | .skip w', w => .skip (Wk.comp w' w)
  | .keep w', .skip w => .skip (Wk.comp w' w)
  | .keep w', .keep w => .keep (Wk.comp w' w)

def renV {Γ Δ : List Ty} {A : Ty} : Wk Δ Γ → Var Γ A → Var Δ A
  | .skip w, v => .s (renV w v)
  | .keep _, .z => .z
  | .keep w, .s v => .s (renV w v)

mutual
def renNe {Γ Δ : List Ty} {A : Ty} (w : Wk Δ Γ) : Ne Γ A → Ne Δ A
  | .var v => .var (renV w v)
  | .app n m => .app (renNe w n) (renNf w m)
  | .fst n => .fst (renNe w n)
  | .snd n => .snd (renNe w n)
def renNf {Γ Δ : List Ty} {A : Ty} (w : Wk Δ Γ) : Nf Γ A → Nf Δ A
  | .ne n => .ne (renNe w n)
  | .lam m => .lam (renNf (.keep w) m)
  | .pair a b => .pair (renNf w a) (renNf w b)
end

/-! ## The Kripke model -/

def Sem : Ty → List Ty → Type
  | .base n, Γ => Nf Γ (.base n)
  | .arr A B, Γ => (Δ : List Ty) → Wk Δ Γ → Sem A Δ → Sem B Δ
  | .prod A B, Γ => Sem A Γ × Sem B Γ

def wkSem : (A : Ty) → {Γ Δ : List Ty} → Wk Δ Γ → Sem A Γ → Sem A Δ
  | .base _, _, _, w, x => renNf w x
  | .arr _ _, _, _, w, f => fun Θ w' a => f Θ (Wk.comp w' w) a
  | .prod A B, _, _, w, p => (wkSem A w p.1, wkSem B w p.2)

/-- reflection and reification, together by recursion on the formula -/
def rr : (A : Ty) → ((Γ : List Ty) → Ne Γ A → Sem A Γ) × ((Γ : List Ty) → Sem A Γ → Nf Γ A)
  | .base _ => (fun _ n => .ne n, fun _ x => x)
  | .arr A B =>
    (fun _ n Δ w a => (rr B).1 Δ (.app (renNe w n) ((rr A).2 Δ a)),
     fun Γ f => .lam ((rr B).2 (A :: Γ) (f (A :: Γ) (.skip (Wk.id Γ)) ((rr A).1 (A :: Γ) (.var .z)))))
  | .prod A B =>
    (fun Γ n => ((rr A).1 Γ (.fst n), (rr B).1 Γ (.snd n)),
     fun Γ p => .pair ((rr A).2 Γ p.1) ((rr B).2 Γ p.2))

def reflect (A : Ty) {Γ : List Ty} (n : Ne Γ A) : Sem A Γ := (rr A).1 Γ n
def reify (A : Ty) {Γ : List Ty} (x : Sem A Γ) : Nf Γ A := (rr A).2 Γ x

def Env (Δ Γ : List Ty) : Type := (A : Ty) → Var Γ A → Sem A Δ

def Env.ext {Δ Γ : List Ty} {A : Ty} (ρ : Env Δ Γ) (a : Sem A Δ) : Env Δ (A :: Γ) :=
  fun _ v => match v with
    | .z => a
    | .s v => ρ _ v

def Env.wk {Δ Θ Γ : List Ty} (w : Wk Θ Δ) (ρ : Env Δ Γ) : Env Θ Γ := fun B v => wkSem B w (ρ B v)

def eval {Γ : List Ty} {A : Ty} : Tm Γ A → {Δ : List Ty} → Env Δ Γ → Sem A Δ
  | .var v, _, ρ => ρ _ v
  | .lam t, _, ρ => fun _ w a => eval t ((ρ.wk w).ext a)
  | .app t u, Δ, ρ => (eval t ρ) Δ (Wk.id Δ) (eval u ρ)
  | .pair t u, _, ρ => (eval t ρ, eval u ρ)
  | .fst t, _, ρ => (eval t ρ).1
  | .snd t, _, ρ => (eval t ρ).2

/-- normalization: every derivation has a normal derivation of the same formula -/
def nf {Γ : List Ty} {A : Ty} (t : Tm Γ A) : Nf Γ A :=
  reify A (eval t (fun B v => reflect B (.var v)))

/-! ## Consequences -/

theorem ne_empty : {Γ : List Ty} → {A : Ty} → Ne Γ A → Γ = [] → False
  | _, _, .var v, e => by cases e; cases v
  | _, _, .app n _, e => ne_empty n e
  | _, _, .fst n, e => ne_empty n e
  | _, _, .snd n, e => ne_empty n e

theorem no_closed_ne {A : Ty} (n : Ne [] A) : False := ne_empty n rfl

/-- consistency: no closed derivation of an atom -/
theorem no_closed_atom (n : Nat) (t : Tm [] (.base n)) : False :=
  match nf t with
  | .ne m => no_closed_ne m

/-- closed normal derivations of an implication end with →I -/
theorem arr_nf {Γ : List Ty} {A B : Ty} (x : Nf Γ (.arr A B)) : ∃ m : Nf (A :: Γ) B, x = .lam m :=
  match x with
  | .lam m => ⟨m, rfl⟩

theorem closed_arr_intro {A B : Ty} (t : Tm [] (.arr A B)) : ∃ m : Nf [A] B, nf t = .lam m :=
  arr_nf (nf t)

end ND

end Found

#print axioms Found.ND.Wk.comp
#print axioms Found.ND.renNe
#print axioms Found.ND.wkSem
#print axioms Found.ND.rr
#print axioms Found.ND.eval
#print axioms Found.ND.nf
#print axioms Found.ND.ne_empty
#print axioms Found.ND.no_closed_ne
#print axioms Found.ND.no_closed_atom
#print axioms Found.ND.closed_arr_intro
#print axioms Found.ND.arr_nf
