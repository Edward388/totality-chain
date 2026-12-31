/-
  T64. found/Internal — the internal language of the setoid topos.

  * Formulas of first-order logic over one sort (de Bruijn variables),
    atoms interpreted by respecting predicates `Pred X`, equality by the
    setoid relation.
  * Semantics in Ω = (Prop, ↔), environments `Nat → X`.
  * Every formula denotes a subobject of the environment setoid (it respects
    pointwise equivalence): the Mitchell–Bénabou reading "formula = map to Ω".
  * Intuitionistic natural deduction with ∀, ∃ and Leibniz equality is sound.

  Lean 4 core only, hand-written proofs, no axioms.

  CIC dependence: truth values = impredicative Prop.
-/
import found.Topos

namespace Found

namespace IL

inductive Form where
  | top : Form
  | bot : Form
  | atom : Nat → Nat → Form      -- predicate symbol, variable
  | eq : Nat → Nat → Form
  | and : Form → Form → Form
  | or : Form → Form → Form
  | imp : Form → Form → Form
  | all : Form → Form
  | ex : Form → Form

def lift (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => f n + 1

def rename (f : Nat → Nat) : Form → Form
  | .top => .top
  | .bot => .bot
  | .atom r i => .atom r (f i)
  | .eq i j => .eq (f i) (f j)
  | .and a b => .and (rename f a) (rename f b)
  | .or a b => .or (rename f a) (rename f b)
  | .imp a b => .imp (rename f a) (rename f b)
  | .all a => .all (rename (lift f) a)
  | .ex a => .ex (rename (lift f) a)

def shift : Form → Form := rename Nat.succ

def instF (i : Nat) : Nat → Nat
  | 0 => i
  | n + 1 => n

/-- `φ[i/0]` -/
def inst (i : Nat) : Form → Form := rename (instF i)

section Sem
variable {X : Setd.{0}} (R : Nat → Pred X)

def cons (x : X.car) (ρ : Nat → X.car) : Nat → X.car
  | 0 => x
  | n + 1 => ρ n

def sem : Form → (Nat → X.car) → Prop
  | .top, _ => True
  | .bot, _ => False
  | .atom r i, ρ => (R r).p (ρ i)
  | .eq i j, ρ => X.eqv (ρ i) (ρ j)
  | .and a b, ρ => sem a ρ ∧ sem b ρ
  | .or a b, ρ => sem a ρ ∨ sem b ρ
  | .imp a b, ρ => sem a ρ → sem b ρ
  | .all a, ρ => ∀ x, sem a (cons x ρ)
  | .ex a, ρ => ∃ x, sem a (cons x ρ)

def EnvEqv (ρ σ : Nat → X.car) : Prop := ∀ n, X.eqv (ρ n) (σ n)

theorem envEqv_symm {ρ σ : Nat → X.car} (h : EnvEqv ρ σ) : EnvEqv σ ρ := fun n => X.symm (h n)

theorem envEqv_cons (x : X.car) {ρ σ : Nat → X.car} (h : EnvEqv ρ σ) :
    EnvEqv (cons x ρ) (cons x σ)
  | 0 => X.refl x
  | n + 1 => h n

/-- every formula respects equivalence of environments: it is a subobject -/
theorem sem_resp : (φ : Form) → ∀ {ρ σ : Nat → X.car}, EnvEqv ρ σ → sem R φ ρ → sem R φ σ
  | .top, _, _, _, h => h
  | .bot, _, _, _, h => h
  | .atom r i, _, _, e, h => (R r).resp (e i) h
  | .eq i j, _, _, e, h => X.trans (X.symm (e i)) (X.trans h (e j))
  | .and a b, _, _, e, h => ⟨sem_resp a e h.1, sem_resp b e h.2⟩
  | .or a b, _, _, e, h => h.elim (fun x => Or.inl (sem_resp a e x)) (fun y => Or.inr (sem_resp b e y))
  | .imp a b, _, _, e, h => fun x => sem_resp b e (h (sem_resp a (envEqv_symm e) x))
  | .all a, _, _, e, h => fun x => sem_resp a (envEqv_cons x e) (h x)
  | .ex a, _, _, e, h => match h with | ⟨x, hx⟩ => ⟨x, sem_resp a (envEqv_cons x e) hx⟩

theorem sem_iff (φ : Form) {ρ σ : Nat → X.car} (e : EnvEqv ρ σ) : sem R φ ρ ↔ sem R φ σ :=
  ⟨sem_resp R φ e, sem_resp R φ (envEqv_symm e)⟩

/-- the environments as a setoid, and a formula as a subobject of it -/
def envS (X : Setd.{0}) : Setd.{0} where
  car := Nat → X.car
  eqv := @EnvEqv X
  refl ρ n := X.refl (ρ n)
  symm h := envEqv_symm h
  trans h k n := X.trans (h n) (k n)

def toPred (φ : Form) : Pred (envS X) := ⟨sem R φ, fun e h => sem_resp R φ e h⟩

theorem env_lift (f : Nat → Nat) (x : X.car) (ρ : Nat → X.car) :
    EnvEqv (fun n => cons x ρ (lift f n)) (cons x (fun n => ρ (f n)))
  | 0 => X.refl x
  | _ + 1 => X.refl _

theorem rename_sem : (φ : Form) → ∀ (f : Nat → Nat) (ρ : Nat → X.car),
    sem R (rename f φ) ρ ↔ sem R φ (fun n => ρ (f n))
  | .top, _, _ => Iff.rfl
  | .bot, _, _ => Iff.rfl
  | .atom _ _, _, _ => Iff.rfl
  | .eq _ _, _, _ => Iff.rfl
  | .and a b, f, ρ =>
    ⟨fun h => ⟨(rename_sem a f ρ).mp h.1, (rename_sem b f ρ).mp h.2⟩,
     fun h => ⟨(rename_sem a f ρ).mpr h.1, (rename_sem b f ρ).mpr h.2⟩⟩
  | .or a b, f, ρ =>
    ⟨fun h => h.elim (fun x => Or.inl ((rename_sem a f ρ).mp x)) (fun y => Or.inr ((rename_sem b f ρ).mp y)),
     fun h => h.elim (fun x => Or.inl ((rename_sem a f ρ).mpr x)) (fun y => Or.inr ((rename_sem b f ρ).mpr y))⟩
  | .imp a b, f, ρ =>
    ⟨fun h x => (rename_sem b f ρ).mp (h ((rename_sem a f ρ).mpr x)),
     fun h x => (rename_sem b f ρ).mpr (h ((rename_sem a f ρ).mp x))⟩
  | .all a, f, ρ =>
    ⟨fun h x => (sem_iff R a (env_lift f x ρ)).mp ((rename_sem a (lift f) (cons x ρ)).mp (h x)),
     fun h x => (rename_sem a (lift f) (cons x ρ)).mpr ((sem_iff R a (env_lift f x ρ)).mpr (h x))⟩
  | .ex a, f, ρ =>
    ⟨fun ⟨x, hx⟩ => ⟨x, (sem_iff R a (env_lift f x ρ)).mp ((rename_sem a (lift f) (cons x ρ)).mp hx)⟩,
     fun ⟨x, hx⟩ => ⟨x, (rename_sem a (lift f) (cons x ρ)).mpr ((sem_iff R a (env_lift f x ρ)).mpr hx)⟩⟩

theorem shift_sem (φ : Form) (x : X.car) (ρ : Nat → X.car) :
    sem R (shift φ) (cons x ρ) ↔ sem R φ ρ := rename_sem R φ Nat.succ (cons x ρ)

theorem env_inst (i : Nat) (ρ : Nat → X.car) :
    EnvEqv (fun n => ρ (instF i n)) (cons (ρ i) ρ)
  | 0 => X.refl _
  | _ + 1 => X.refl _

theorem inst_sem (φ : Form) (i : Nat) (ρ : Nat → X.car) :
    sem R (inst i φ) ρ ↔ sem R φ (cons (ρ i) ρ) :=
  (rename_sem R φ (instF i) ρ).trans (sem_iff R φ (env_inst i ρ))

end Sem

/-! ## Natural deduction -/

inductive In : Form → List Form → Prop where
  | here (a : Form) (l : List Form) : In a (a :: l)
  | there (a b : Form) (l : List Form) : In a l → In a (b :: l)

inductive Deriv : List Form → Form → Prop where
  | hyp {Γ a} : In a Γ → Deriv Γ a
  | topI {Γ} : Deriv Γ .top
  | botE {Γ a} : Deriv Γ .bot → Deriv Γ a
  | andI {Γ a b} : Deriv Γ a → Deriv Γ b → Deriv Γ (.and a b)
  | andE1 {Γ a b} : Deriv Γ (.and a b) → Deriv Γ a
  | andE2 {Γ a b} : Deriv Γ (.and a b) → Deriv Γ b
  | orI1 {Γ a b} : Deriv Γ a → Deriv Γ (.or a b)
  | orI2 {Γ a b} : Deriv Γ b → Deriv Γ (.or a b)
  | orE {Γ a b c} : Deriv Γ (.or a b) → Deriv (a :: Γ) c → Deriv (b :: Γ) c → Deriv Γ c
  | impI {Γ a b} : Deriv (a :: Γ) b → Deriv Γ (.imp a b)
  | impE {Γ a b} : Deriv Γ (.imp a b) → Deriv Γ a → Deriv Γ b
  | allI {Γ a} : Deriv (Γ.map shift) a → Deriv Γ (.all a)
  | allE {Γ a} (i : Nat) : Deriv Γ (.all a) → Deriv Γ (inst i a)
  | exI {Γ a} (i : Nat) : Deriv Γ (inst i a) → Deriv Γ (.ex a)
  | exE {Γ a c} : Deriv Γ (.ex a) → Deriv (a :: Γ.map shift) (shift c) → Deriv Γ c
  | eqRefl {Γ} (i : Nat) : Deriv Γ (.eq i i)
  | eqSubst {Γ a} (i j : Nat) : Deriv Γ (.eq i j) → Deriv Γ (inst i a) → Deriv Γ (inst j a)

section Sound
variable {X : Setd.{0}} (R : Nat → Pred X)

def AllTrue (ρ : Nat → X.car) : List Form → Prop
  | [] => True
  | a :: l => sem R a ρ ∧ AllTrue ρ l

theorem allTrue_in {ρ : Nat → X.car} {a : Form} {Γ : List Form} (m : In a Γ) :
    AllTrue R ρ Γ → sem R a ρ := by
  induction m with
  | here _ => exact fun h => h.1
  | there _ _ _ ih => exact fun h => ih h.2

theorem allTrue_shift (x : X.car) (ρ : Nat → X.car) :
    (Γ : List Form) → AllTrue R ρ Γ → AllTrue R (cons x ρ) (Γ.map shift)
  | [], _ => trivial
  | a :: l, h => ⟨(shift_sem R a x ρ).mpr h.1, allTrue_shift x ρ l h.2⟩

/-- soundness of intuitionistic natural deduction in the setoid topos -/
theorem soundness {Γ : List Form} {φ : Form} (d : Deriv Γ φ) :
    ∀ ρ : Nat → X.car, AllTrue R ρ Γ → sem R φ ρ := by
  induction d with
  | hyp m => exact fun ρ h => allTrue_in R m h
  | topI => exact fun _ _ => trivial
  | botE _ ih => exact fun ρ h => (ih ρ h).elim
  | andI _ _ iha ihb => exact fun ρ h => ⟨iha ρ h, ihb ρ h⟩
  | andE1 _ ih => exact fun ρ h => (ih ρ h).1
  | andE2 _ ih => exact fun ρ h => (ih ρ h).2
  | orI1 _ ih => exact fun ρ h => Or.inl (ih ρ h)
  | orI2 _ ih => exact fun ρ h => Or.inr (ih ρ h)
  | orE _ _ _ ih iha ihb =>
    exact fun ρ h => (ih ρ h).elim (fun x => iha ρ ⟨x, h⟩) (fun y => ihb ρ ⟨y, h⟩)
  | impI _ ih => exact fun ρ h x => ih ρ ⟨x, h⟩
  | impE _ _ ihf iha => exact fun ρ h => ihf ρ h (iha ρ h)
  | allI _ ih => exact fun ρ h x => ih (cons x ρ) (allTrue_shift R x ρ _ h)
  | allE i _ ih => exact fun ρ h => (inst_sem R _ i ρ).mpr (ih ρ h (ρ i))
  | exI i _ ih => exact fun ρ h => ⟨ρ i, (inst_sem R _ i ρ).mp (ih ρ h)⟩
  | exE _ _ ih ihc =>
    exact fun ρ h => match ih ρ h with
      | ⟨x, hx⟩ => (shift_sem R _ x ρ).mp (ihc (cons x ρ) ⟨hx, allTrue_shift R x ρ _ h⟩)
  | eqRefl i => exact fun ρ _ => X.refl (ρ i)
  | @eqSubst _ a i j _ _ ihe iha =>
    exact fun ρ h =>
      have e : EnvEqv (cons (ρ i) ρ) (cons (ρ j) ρ) := fun n =>
        match n with
        | 0 => ihe ρ h
        | _ + 1 => X.refl _
      (inst_sem R a j ρ).mpr (sem_resp R a e ((inst_sem R a i ρ).mp (iha ρ h)))

/-- consistency: ⊥ is not derivable from no hypotheses (any inhabited sort) -/
theorem consistent (R : Nat → Pred X) (x : X.car) : ¬ Deriv [] .bot :=
  fun d => soundness (X := X) R d (fun _ => x) trivial

end Sound

/-- an example derivation: ∀x (P x) → ∃x (P x), on an inhabited sort -/
theorem ex_all_ex : Deriv [] (.imp (.all (.atom 0 0)) (.ex (.atom 0 0))) :=
  .impI (.exI 0 (.allE 0 (.hyp (.here _ _))))

end IL

end Found

#print axioms Found.IL.sem_resp
#print axioms Found.IL.sem_iff
#print axioms Found.IL.toPred
#print axioms Found.IL.rename_sem
#print axioms Found.IL.shift_sem
#print axioms Found.IL.inst_sem
#print axioms Found.IL.allTrue_in
#print axioms Found.IL.allTrue_shift
#print axioms Found.IL.soundness
#print axioms Found.IL.consistent
#print axioms Found.IL.ex_all_ex
#print axioms Found.IL.envEqv_symm
#print axioms Found.IL.envEqv_cons
#print axioms Found.IL.env_lift
#print axioms Found.IL.env_inst
