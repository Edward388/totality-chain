/-
  T124 (b), part 2. found/Zinf — Schütte's infinitary arithmetic Z∞.
  Formulas of arithmetic in negation normal form are evaluated in an
  environment ρ (no substitution needed); sequents are lists of
  (formula, environment) items; ∀ has the ω-rule.  Derivations carry a height
  (an ordinal notation below ε₀, found/Ordinal) and a cut bound r: every
  premise is strictly lower, and cut formulas have rank < r.
  Part 2: syntax, derivations, weakening, raising heights, deleting false
  atoms, and the consistency of cut-free derivations.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.OrdArith

namespace Found

namespace Zinf

open _root_.Found.Ord

inductive Tm where
  | var : Nat → Tm
  | zero : Tm
  | succ : Tm → Tm
  | add : Tm → Tm → Tm
  | mul : Tm → Tm → Tm

def ev (ρ : Nat → Nat) : Tm → Nat
  | .var i => ρ i
  | .zero => 0
  | .succ t => ev ρ t + 1
  | .add s t => ev ρ s + ev ρ t
  | .mul s t => ev ρ s * ev ρ t

inductive Fm where
  | eq : Tm → Tm → Fm
  | ne : Tm → Tm → Fm
  | and : Fm → Fm → Fm
  | or : Fm → Fm → Fm
  | all : Fm → Fm
  | ex : Fm → Fm

def dual : Fm → Fm
  | .eq s t => .ne s t
  | .ne s t => .eq s t
  | .and a b => .or (dual a) (dual b)
  | .or a b => .and (dual a) (dual b)
  | .all a => .ex (dual a)
  | .ex a => .all (dual a)

def rk : Fm → Nat
  | .eq _ _ => 0
  | .ne _ _ => 0
  | .and a b => rk a + rk b + 1
  | .or a b => rk a + rk b + 1
  | .all a => rk a + 1
  | .ex a => rk a + 1

theorem rk_dual : (a : Fm) → rk (dual a) = rk a
  | .eq _ _ => rfl
  | .ne _ _ => rfl
  | .and a b => by show rk (dual a) + rk (dual b) + 1 = _; rw [rk_dual a, rk_dual b]; rfl
  | .or a b => by show rk (dual a) + rk (dual b) + 1 = _; rw [rk_dual a, rk_dual b]; rfl
  | .all a => congrArg (· + 1) (rk_dual a)
  | .ex a => congrArg (· + 1) (rk_dual a)

def cons (n : Nat) (ρ : Nat → Nat) : Nat → Nat
  | 0 => n
  | k + 1 => ρ k

/-- a true atom in an environment -/
def TrueAt : Fm → (Nat → Nat) → Prop
  | .eq s t, ρ => ev ρ s = ev ρ t
  | .ne s t, ρ => ev ρ s ≠ ev ρ t
  | .and _ _, _ => False
  | .or _ _, _ => False
  | .all _, _ => False
  | .ex _, _ => False

abbrev Item := Fm × (Nat → Nat)

inductive Der : ON → Nat → List Item → Prop where
  | ax {α r Γ} (A : Fm) (ρ : Nat → Nat) : (A, ρ) ∈ Γ → TrueAt A ρ → Der α r Γ
  | and {α r Γ} (A B : Fm) (ρ : Nat → Nat) (β γ : ON) : (.and A B, ρ) ∈ Γ →
      Der β r ((A, ρ) :: Γ) → Der γ r ((B, ρ) :: Γ) → Lt β α → Lt γ α → Der α r Γ
  | orL {α r Γ} (A B : Fm) (ρ : Nat → Nat) (β : ON) : (.or A B, ρ) ∈ Γ →
      Der β r ((A, ρ) :: Γ) → Lt β α → Der α r Γ
  | orR {α r Γ} (A B : Fm) (ρ : Nat → Nat) (β : ON) : (.or A B, ρ) ∈ Γ →
      Der β r ((B, ρ) :: Γ) → Lt β α → Der α r Γ
  | all {α r Γ} (A : Fm) (ρ : Nat → Nat) (β : Nat → ON) : (.all A, ρ) ∈ Γ →
      (∀ n, Der (β n) r ((A, cons n ρ) :: Γ)) → (∀ n, Lt (β n) α) → Der α r Γ
  | ex {α r Γ} (A : Fm) (ρ : Nat → Nat) (n : Nat) (β : ON) : (.ex A, ρ) ∈ Γ →
      Der β r ((A, cons n ρ) :: Γ) → Lt β α → Der α r Γ
  | cut {α r Γ} (C : Fm) (ρ : Nat → Nat) (β γ : ON) : rk C < r →
      Der β r ((C, ρ) :: Γ) → Der γ r ((dual C, ρ) :: Γ) → Lt β α → Lt γ α → Der α r Γ

def Sub (Γ Δ : List Item) : Prop := ∀ x, x ∈ Γ → x ∈ Δ

theorem sub_cons {Γ Δ : List Item} (x : Item) (h : Sub Γ Δ) : Sub (x :: Γ) (x :: Δ) := fun y m => by
  cases m with
  | head => exact .head _
  | tail _ m' => exact .tail _ (h y m')

/-- weakening -/
theorem weaken {α r Γ} (d : Der α r Γ) : ∀ {Δ}, Sub Γ Δ → Der α r Δ := by
  induction d with
  | ax A ρ m t => exact fun h => .ax A ρ (h _ m) t
  | and A B ρ β γ m _ _ h1 h2 ih1 ih2 => exact fun h => .and A B ρ β γ (h _ m) (ih1 (sub_cons _ h)) (ih2 (sub_cons _ h)) h1 h2
  | orL A B ρ β m _ h1 ih => exact fun h => .orL A B ρ β (h _ m) (ih (sub_cons _ h)) h1
  | orR A B ρ β m _ h1 ih => exact fun h => .orR A B ρ β (h _ m) (ih (sub_cons _ h)) h1
  | all A ρ β m _ h1 ih => exact fun h => .all A ρ β (h _ m) (fun n => ih n (sub_cons _ h)) h1
  | ex A ρ n β m _ h1 ih => exact fun h => .ex A ρ n β (h _ m) (ih (sub_cons _ h)) h1
  | cut C ρ β γ hr _ _ h1 h2 ih1 ih2 => exact fun h => .cut C ρ β γ hr (ih1 (sub_cons _ h)) (ih2 (sub_cons _ h)) h1 h2

/-- raising the height -/
theorem raise {α r Γ} (d : Der α r Γ) : ∀ {α'}, Lt α α' → Der α' r Γ := by
  induction d with
  | ax A ρ m t => exact fun _ => .ax A ρ m t
  | and A B ρ β γ m d1 d2 h1 h2 _ _ => exact fun h => .and A B ρ β γ m d1 d2 (lt_trans _ _ _ h1 h) (lt_trans _ _ _ h2 h)
  | orL A B ρ β m d1 h1 _ => exact fun h => .orL A B ρ β m d1 (lt_trans _ _ _ h1 h)
  | orR A B ρ β m d1 h1 _ => exact fun h => .orR A B ρ β m d1 (lt_trans _ _ _ h1 h)
  | all A ρ β m d1 h1 _ => exact fun h => .all A ρ β m d1 (fun n => lt_trans _ _ _ (h1 n) h)
  | ex A ρ n β m d1 h1 _ => exact fun h => .ex A ρ n β m d1 (lt_trans _ _ _ h1 h)
  | cut C ρ β γ hr d1 d2 h1 h2 _ _ => exact fun h => .cut C ρ β γ hr d1 d2 (lt_trans _ _ _ h1 h) (lt_trans _ _ _ h2 h)

/-- a sequent of false atoms only -/
def AllFalse (Γ : List Item) : Prop := ∀ x, x ∈ Γ → ∃ s t, (x.1 = .eq s t ∨ x.1 = .ne s t) ∧ ¬ TrueAt x.1 x.2

/-- consistency of cut-free derivations: no sequent of false atoms is derivable without cuts -/
theorem cutfree_consistent' {α r Γ} (d : Der α r Γ) (hr0 : r = 0) : ¬ AllFalse Γ := by
  induction d with
  | ax A ρ m t => exact fun h => match h _ m with | ⟨_, _, _, hf⟩ => hf t
  | and A B ρ _ _ m _ _ _ _ _ _ => exact fun h => match h _ m with
      | ⟨_, _, Or.inl e, _⟩ => Fm.noConfusion e
      | ⟨_, _, Or.inr e, _⟩ => Fm.noConfusion e
  | orL A B ρ _ m _ _ _ => exact fun h => match h _ m with
      | ⟨_, _, Or.inl e, _⟩ => Fm.noConfusion e
      | ⟨_, _, Or.inr e, _⟩ => Fm.noConfusion e
  | orR A B ρ _ m _ _ _ => exact fun h => match h _ m with
      | ⟨_, _, Or.inl e, _⟩ => Fm.noConfusion e
      | ⟨_, _, Or.inr e, _⟩ => Fm.noConfusion e
  | all A ρ _ m _ _ _ => exact fun h => match h _ m with
      | ⟨_, _, Or.inl e, _⟩ => Fm.noConfusion e
      | ⟨_, _, Or.inr e, _⟩ => Fm.noConfusion e
  | ex A ρ _ _ m _ _ _ => exact fun h => match h _ m with
      | ⟨_, _, Or.inl e, _⟩ => Fm.noConfusion e
      | ⟨_, _, Or.inr e, _⟩ => Fm.noConfusion e
  | cut C ρ _ _ hr _ _ _ _ _ _ => exact absurd (hr0 ▸ hr) (Nat.not_lt_zero _)

theorem cutfree_consistent {α Γ} (d : Der α 0 Γ) : ¬ AllFalse Γ := cutfree_consistent' d rfl

/-- in particular 0 = 1 has no cut-free derivation -/
theorem no_cutfree_false (α : ON) (ρ : Nat → Nat) : ¬ Der α 0 [(.eq .zero (.succ .zero), ρ)] :=
  fun d => cutfree_consistent d (fun x m => by
    cases m with
    | head => exact ⟨.zero, .succ .zero, Or.inl rfl, fun e => Nat.noConfusion e⟩
    | tail _ m' => exact nomatch m')

/-! ## Part 3: inversion, reduction, elimination -/

def fstF : Fm → Fm
  | .eq _ _ => .eq .zero .zero
  | .ne _ _ => .eq .zero .zero
  | .and a _ => a
  | .or a _ => a
  | .all a => a
  | .ex a => a

def sndF : Fm → Fm
  | .eq _ _ => .eq .zero .zero
  | .ne _ _ => .eq .zero .zero
  | .and _ b => b
  | .or _ b => b
  | .all a => a
  | .ex a => a

def tagF : Fm → Nat
  | .eq _ _ => 0
  | .ne _ _ => 1
  | .and _ _ => 2
  | .or _ _ => 3
  | .all _ => 4
  | .ex _ => 5

theorem beqN_refl : (n : Nat) → Nat.beq n n = true
  | 0 => rfl
  | n + 1 => beqN_refl n

theorem tag_ne {A B : Fm} (e : A = B) (h : Nat.beq (tagF A) (tagF B) = false) : False :=
  Bool.noConfusion (h.symm.trans ((congrArg (fun x => Nat.beq (tagF x) (tagF B)) e).trans (beqN_refl _)))

theorem item_fst {x y : Item} (e : x = y) : x.1 = y.1 := congrArg Prod.fst e
theorem item_snd {x y : Item} (e : x = y) : x.2 = y.2 := congrArg Prod.snd e

theorem swap2' (a b : Item) (Γ : List Item) : Sub (a :: Γ) (a :: b :: Γ) := fun _ m => by
  cases m with
  | head => exact .head _
  | tail _ m' => exact .tail _ (.tail _ m')

theorem mem_cons' {x y : Item} {l : List Item} (m : x ∈ y :: l) : x = y ∨ x ∈ l := by
  cases m with
  | head => exact Or.inl rfl
  | tail _ m' => exact Or.inr m'

theorem swap2 (a b : Item) (Γ : List Item) : Sub (a :: b :: Γ) (b :: a :: Γ) := fun _ m =>
  (mem_cons' m).elim (fun e => e ▸ .tail _ (.head _)) (fun m' =>
    (mem_cons' m').elim (fun e => e ▸ .head _) (fun m'' => .tail _ (.tail _ m'')))

theorem dup1 (a : Item) (Γ : List Item) : Sub (a :: a :: Γ) (a :: Γ) := fun _ m =>
  (mem_cons' m).elim (fun e => e ▸ .head _) id

/-- the context bookkeeping used by every inversion step: if Δ ⊆ C :: Γ then
  X :: Δ ⊆ C :: X :: Γ -/
theorem sub_push {C : Item} {Δ Γ : List Item} (h : Sub Δ (C :: Γ)) (X : Item) : Sub (X :: Δ) (C :: X :: Γ) :=
  fun z m => (mem_cons' m).elim (fun e => e ▸ .tail _ (.head _)) (fun m' =>
    (mem_cons' (h z m')).elim (fun e => e ▸ .head _) (fun m'' => .tail _ (.tail _ m'')))

/-- re-attach: from D :: X :: Γ get X :: D :: Γ -/
theorem fix_order {α r} {D X : Item} {Γ : List Item} (d : Der α r (D :: X :: Γ)) : Der α r (X :: D :: Γ) :=
  weaken d (swap2 D X Γ)

/-- generic inversion: an item C whose only rules are given by `prem` can be
  replaced by any item D such that every rule with principal C yields D;
  stated concretely for ∧ (left/right), ∀ (each n), and false atoms. -/
theorem inv_gen (C : Item) (D : Item) (hax : ¬ TrueAt C.1 C.2)
    (hand : ∀ A B ρ β γ r Γ', (Fm.and A B, ρ) = C → Der β r ((A, ρ) :: Γ') → Der γ r ((B, ρ) :: Γ') →
      ∀ α, Lt β α → Lt γ α → (∀ Δ', Sub ((A, ρ) :: Γ') (C :: Δ') → Der β r (D :: Δ')) →
      (∀ Δ', Sub ((B, ρ) :: Γ') (C :: Δ') → Der γ r (D :: Δ')) → ∀ Γ, Sub Γ' (C :: Γ) → Der α r (D :: Γ))
    (hor : ∀ A B ρ, (Fm.or A B, ρ) ≠ C)
    (hall : ∀ A ρ (β : Nat → ON) r Γ', (Fm.all A, ρ) = C → (∀ n, Der (β n) r ((A, cons n ρ) :: Γ')) →
      ∀ α, (∀ n, Lt (β n) α) → (∀ n Δ', Sub ((A, cons n ρ) :: Γ') (C :: Δ') → Der (β n) r (D :: Δ')) →
      ∀ Γ, Sub Γ' (C :: Γ) → Der α r (D :: Γ))
    (hex : ∀ A ρ, (Fm.ex A, ρ) ≠ C)
    {α r Δ} (d : Der α r Δ) : ∀ Γ, Sub Δ (C :: Γ) → Der α r (D :: Γ) := by
  induction d with
  | ax A ρ m t =>
    intro Γ h
    exact (mem_cons' (h _ m)).elim (fun e => absurd (e ▸ t) hax) (fun m' => .ax A ρ (.tail _ m') t)
  | @and α' r' Γ' A B ρ β γ m d1 d2 h1 h2 ih1 ih2 =>
    intro Γ h
    exact (mem_cons' (h _ m)).elim
      (fun e => hand A B ρ β γ r' Γ' e d1 d2 α' h1 h2 ih1 ih2 Γ h)
      (fun m' => .and A B ρ β γ (.tail _ m') (fix_order (ih1 _ (sub_push h _))) (fix_order (ih2 _ (sub_push h _))) h1 h2)
  | orL A B ρ β m d1 h1 ih =>
    intro Γ h
    exact (mem_cons' (h _ m)).elim (fun e => absurd e (hor A B ρ))
      (fun m' => .orL A B ρ β (.tail _ m') (fix_order (ih _ (sub_push h _))) h1)
  | orR A B ρ β m d1 h1 ih =>
    intro Γ h
    exact (mem_cons' (h _ m)).elim (fun e => absurd e (hor A B ρ))
      (fun m' => .orR A B ρ β (.tail _ m') (fix_order (ih _ (sub_push h _))) h1)
  | @all α' r' Γ' A ρ β m d1 h1 ih =>
    intro Γ h
    exact (mem_cons' (h _ m)).elim
      (fun e => hall A ρ β r' Γ' e d1 α' h1 ih Γ h)
      (fun m' => .all A ρ β (.tail _ m') (fun n => fix_order (ih n _ (sub_push h _))) h1)
  | ex A ρ n β m d1 h1 ih =>
    intro Γ h
    exact (mem_cons' (h _ m)).elim (fun e => absurd e (hex A ρ))
      (fun m' => .ex A ρ n β (.tail _ m') (fix_order (ih _ (sub_push h _))) h1)
  | cut C' ρ β γ hr d1 d2 h1 h2 ih1 ih2 =>
    intro Γ h
    exact .cut C' ρ β γ hr (fix_order (ih1 _ (sub_push h _))) (fix_order (ih2 _ (sub_push h _))) h1 h2

theorem and_ne_or (A B A' B' : Fm) (ρ ρ' : Nat → Nat) : (Fm.or A' B', ρ') ≠ (Fm.and A B, ρ) :=
  fun e => tag_ne (item_fst e) rfl
theorem ex_ne_and (A A' B : Fm) (ρ ρ' : Nat → Nat) : (Fm.ex A', ρ') ≠ (Fm.and A B, ρ) :=
  fun e => tag_ne (item_fst e) rfl
theorem or_ne_all (A A' B' : Fm) (ρ ρ' : Nat → Nat) : (Fm.or A' B', ρ') ≠ (Fm.all A, ρ) :=
  fun e => tag_ne (item_fst e) rfl
theorem ex_ne_all (A A' : Fm) (ρ ρ' : Nat → Nat) : (Fm.ex A', ρ') ≠ (Fm.all A, ρ) :=
  fun e => tag_ne (item_fst e) rfl

theorem inv_andL (A B : Fm) (ρ : Nat → Nat) {α r Δ} (d : Der α r Δ) (Γ : List Item)
    (h : Sub Δ ((.and A B, ρ) :: Γ)) : Der α r ((A, ρ) :: Γ) :=
  inv_gen (.and A B, ρ) (A, ρ) id
    (fun A' B' ρ' β _ _ Γ' e _ _ α' h1 _ ih1 _ Γ'' hs => by
      have hA : A' = A := congrArg fstF (item_fst e)
      have hρ : ρ' = ρ := item_snd e
      subst hA hρ
      exact raise (weaken (ih1 _ (sub_push hs _)) (dup1 _ _)) h1)
    (fun A' B' ρ' => and_ne_or A B A' B' ρ ρ')
    (fun _ _ _ _ _ e => absurd (item_fst e) (fun e' => tag_ne e' rfl))
    (fun A' ρ' => ex_ne_and A A' B ρ ρ') d Γ h

theorem inv_andR (A B : Fm) (ρ : Nat → Nat) {α r Δ} (d : Der α r Δ) (Γ : List Item)
    (h : Sub Δ ((.and A B, ρ) :: Γ)) : Der α r ((B, ρ) :: Γ) :=
  inv_gen (.and A B, ρ) (B, ρ) id
    (fun A' B' ρ' _ γ _ Γ' e _ _ α' _ h2 _ ih2 Γ'' hs => by
      have hB : B' = B := congrArg sndF (item_fst e)
      have hρ : ρ' = ρ := item_snd e
      subst hB hρ
      exact raise (weaken (ih2 _ (sub_push hs _)) (dup1 _ _)) h2)
    (fun A' B' ρ' => and_ne_or A B A' B' ρ ρ')
    (fun _ _ _ _ _ e => absurd (item_fst e) (fun e' => tag_ne e' rfl))
    (fun A' ρ' => ex_ne_and A A' B ρ ρ') d Γ h

theorem inv_all (A : Fm) (ρ : Nat → Nat) (n : Nat) {α r Δ} (d : Der α r Δ) (Γ : List Item)
    (h : Sub Δ ((.all A, ρ) :: Γ)) : Der α r ((A, cons n ρ) :: Γ) :=
  inv_gen (.all A, ρ) (A, cons n ρ) id
    (fun _ _ _ _ _ _ _ e => absurd (item_fst e) (fun e' => tag_ne e' rfl))
    (fun A' B' ρ' => or_ne_all A A' B' ρ ρ')
    (fun A' ρ' β _ Γ' e _ α' h1 ih Γ'' hs => by
      have hA : A' = A := congrArg fstF (item_fst e)
      have hρ : ρ' = ρ := item_snd e
      subst hA hρ
      exact raise (weaken (ih n _ (sub_push hs _)) (dup1 _ _)) (h1 n))
    (fun A' ρ' => ex_ne_all A A' ρ ρ') d Γ h

def IsAtom (A : Fm) : Prop := tagF A = 0 ∨ tagF A = 1

theorem not_atom_of {A B : Fm} (e : A = B) (hA : tagF A ≠ 0 ∧ tagF A ≠ 1) (hB : IsAtom B) : False :=
  hB.elim (fun h => hA.1 (by rw [e]; exact h)) (fun h => hA.2 (by rw [e]; exact h))

/-- deleting a false atom -/
theorem del_false (C : Item) (hC : ¬ TrueAt C.1 C.2) (ha : IsAtom C.1) {α r Δ} (d : Der α r Δ) :
    ∀ Γ, Sub Δ (C :: Γ) → Der α r Γ := by
  induction d with
  | ax A ρ m t =>
    intro Γ h
    exact (mem_cons' (h _ m)).elim (fun e => absurd (e ▸ t) hC) (fun m' => .ax A ρ m' t)
  | and A B ρ β γ m d1 d2 h1 h2 ih1 ih2 =>
    intro Γ h
    exact (mem_cons' (h _ m)).elim
      (fun e => (not_atom_of (item_fst e) ⟨fun e' => Nat.noConfusion e', fun e' => Nat.noConfusion (Nat.succ.inj e')⟩ ha).elim)
      (fun m' => .and A B ρ β γ m' (ih1 _ (sub_push h _)) (ih2 _ (sub_push h _)) h1 h2)
  | orL A B ρ β m d1 h1 ih =>
    intro Γ h
    exact (mem_cons' (h _ m)).elim
      (fun e => (not_atom_of (item_fst e) ⟨fun e' => Nat.noConfusion e', fun e' => Nat.noConfusion (Nat.succ.inj e')⟩ ha).elim)
      (fun m' => .orL A B ρ β m' (ih _ (sub_push h _)) h1)
  | orR A B ρ β m d1 h1 ih =>
    intro Γ h
    exact (mem_cons' (h _ m)).elim
      (fun e => (not_atom_of (item_fst e) ⟨fun e' => Nat.noConfusion e', fun e' => Nat.noConfusion (Nat.succ.inj e')⟩ ha).elim)
      (fun m' => .orR A B ρ β m' (ih _ (sub_push h _)) h1)
  | all A ρ β m d1 h1 ih =>
    intro Γ h
    exact (mem_cons' (h _ m)).elim
      (fun e => (not_atom_of (item_fst e) ⟨fun e' => Nat.noConfusion e', fun e' => Nat.noConfusion (Nat.succ.inj e')⟩ ha).elim)
      (fun m' => .all A ρ β m' (fun n => ih n _ (sub_push h _)) h1)
  | ex A ρ n β m d1 h1 ih =>
    intro Γ h
    exact (mem_cons' (h _ m)).elim
      (fun e => (not_atom_of (item_fst e) ⟨fun e' => Nat.noConfusion e', fun e' => Nat.noConfusion (Nat.succ.inj e')⟩ ha).elim)
      (fun m' => .ex A ρ n β m' (ih _ (sub_push h _)) h1)
  | cut C' ρ β γ hr d1 d2 h1 h2 ih1 ih2 =>
    intro Γ h
    exact .cut C' ρ β γ hr (ih1 _ (sub_push h _)) (ih2 _ (sub_push h _)) h1 h2

/-! ## the reduction lemma -/

def Pos : Fm → Prop
  | .eq _ _ => True
  | .ne _ _ => True
  | .and _ _ => True
  | .or _ _ => False
  | .all _ => True
  | .ex _ => False

theorem add_zero_r : (x : ON) → add x .zero = x
  | .zero => rfl
  | .oadd _ _ _ => rfl

theorem raise_add {α r Γ} (d : Der α r Γ) (β : ON) : Der (add α β) r Γ := by
  cases β with
  | zero => rw [add_zero_r]; exact d
  | oadd a n b => exact raise d (lt_add_pos α a n b)

theorem lt_add_of_lt {α β β0 : ON} (h : Lt β0 β) : Lt α (add α β) := by
  cases β with
  | zero => exact absurd h (fun h' => by cases β0 <;> exact C3.noConfusion h')
  | oadd a n b => exact lt_add_pos α a n b

theorem dual_and (A B : Fm) : dual (.and A B) = .or (dual A) (dual B) := rfl
theorem dual_all (A : Fm) : dual (.all A) = .ex (dual A) := rfl

/-- reduction: a cut on a positive formula C (rank ≤ r) whose two sides are
  derived with bound r is replaced by derivations of lower rank, at height α + β -/
theorem red (C : Fm) (ρ : Nat → Nat) (hpos : Pos C) (r : Nat) (hrk : rk C ≤ r) (α : ON)
    {β Δ} (d : Der β r Δ) : ∀ Γ, Sub Δ ((dual C, ρ) :: Γ) → Der α r ((C, ρ) :: Γ) → Der (add α β) r Γ := by
  induction d with
  | ax A ρ' m t =>
    intro Γ h dC
    exact (mem_cons' (h _ m)).elim
      (fun e => by
        have hA : A = dual C := item_fst e
        have hρ : ρ' = ρ := item_snd e
        subst hρ
        cases C with
        | eq s u =>
          subst hA
          exact raise_add (del_false (.eq s u, ρ') (fun t' => t t') (Or.inl rfl) dC Γ (fun _ m => m)) _
        | ne s u =>
          subst hA
          exact raise_add (del_false (.ne s u, ρ') (fun t' => t' t) (Or.inr rfl) dC Γ (fun _ m => m)) _
        | and A1 B1 => subst hA; exact t.elim
        | or A1 B1 => exact hpos.elim
        | all A1 => subst hA; exact t.elim
        | ex A1 => exact hpos.elim)
      (fun m' => .ax A ρ' m' t)
  | and A B ρ' β1 β2 m d1 d2 h1 h2 ih1 ih2 =>
    intro Γ h dC
    exact (mem_cons' (h _ m)).elim
      (fun e => by
        cases C with
        | eq _ _ => exact absurd (item_fst e) (fun e' => tag_ne e' rfl)
        | ne _ _ => exact absurd (item_fst e) (fun e' => tag_ne e' rfl)
        | and _ _ => exact absurd (item_fst e) (fun e' => tag_ne e' rfl)
        | or _ _ => exact hpos.elim
        | all _ => exact absurd (item_fst e) (fun e' => tag_ne e' rfl)
        | ex _ => exact hpos.elim)
      (fun m' => .and A B ρ' (add α β1) (add α β2) m'
        (ih1 hrk _ (sub_push h _) (weaken dC (swap2' _ _ _))) (ih2 hrk _ (sub_push h _) (weaken dC (swap2' _ _ _)))
        (add_mono α _ _ h1) (add_mono α _ _ h2))
  | orL A B ρ' β1 m d1 h1 ih =>
    intro Γ h dC
    exact (mem_cons' (h _ m)).elim
      (fun e => by
        have hρ : ρ' = ρ := item_snd e
        subst hρ
        cases C with
        | eq _ _ => exact absurd (item_fst e) (fun e' => tag_ne e' rfl)
        | ne _ _ => exact absurd (item_fst e) (fun e' => tag_ne e' rfl)
        | and A1 B1 =>
          have hA : A = dual A1 := congrArg fstF (item_fst e)
          subst hA
          have dI := ih hrk _ (sub_push h _) (weaken dC (swap2' _ _ _))
          have dA := inv_andL A1 B1 ρ' dC Γ (fun _ m => m)
          have hr := Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_add_right (rk A1) (rk B1))) hrk
          exact .cut A1 ρ' α (add α β1) hr dA dI (lt_add_of_lt h1) (add_mono α _ _ h1)
        | or _ _ => exact hpos.elim
        | all _ => exact absurd (item_fst e) (fun e' => tag_ne e' rfl)
        | ex _ => exact hpos.elim)
      (fun m' => .orL A B ρ' (add α β1) m' (ih hrk _ (sub_push h _) (weaken dC (swap2' _ _ _))) (add_mono α _ _ h1))
  | orR A B ρ' β1 m d1 h1 ih =>
    intro Γ h dC
    exact (mem_cons' (h _ m)).elim
      (fun e => by
        have hρ : ρ' = ρ := item_snd e
        subst hρ
        cases C with
        | eq _ _ => exact absurd (item_fst e) (fun e' => tag_ne e' rfl)
        | ne _ _ => exact absurd (item_fst e) (fun e' => tag_ne e' rfl)
        | and A1 B1 =>
          have hB : B = dual B1 := congrArg sndF (item_fst e)
          subst hB
          have dI := ih hrk _ (sub_push h _) (weaken dC (swap2' _ _ _))
          have dB := inv_andR A1 B1 ρ' dC Γ (fun _ m => m)
          have hr := Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_add_left (rk B1) (rk A1))) hrk
          exact .cut B1 ρ' α (add α β1) hr dB dI (lt_add_of_lt h1) (add_mono α _ _ h1)
        | or _ _ => exact hpos.elim
        | all _ => exact absurd (item_fst e) (fun e' => tag_ne e' rfl)
        | ex _ => exact hpos.elim)
      (fun m' => .orR A B ρ' (add α β1) m' (ih hrk _ (sub_push h _) (weaken dC (swap2' _ _ _))) (add_mono α _ _ h1))
  | all A ρ' βs m d1 h1 ih =>
    intro Γ h dC
    exact (mem_cons' (h _ m)).elim
      (fun e => by
        cases C with
        | eq _ _ => exact absurd (item_fst e) (fun e' => tag_ne e' rfl)
        | ne _ _ => exact absurd (item_fst e) (fun e' => tag_ne e' rfl)
        | and _ _ => exact absurd (item_fst e) (fun e' => tag_ne e' rfl)
        | or _ _ => exact hpos.elim
        | all _ => exact absurd (item_fst e) (fun e' => tag_ne e' rfl)
        | ex _ => exact hpos.elim)
      (fun m' => .all A ρ' (fun n => add α (βs n)) m'
        (fun n => ih n hrk _ (sub_push h _) (weaken dC (swap2' _ _ _))) (fun n => add_mono α _ _ (h1 n)))
  | ex A ρ' n β1 m d1 h1 ih =>
    intro Γ h dC
    exact (mem_cons' (h _ m)).elim
      (fun e => by
        have hρ : ρ' = ρ := item_snd e
        subst hρ
        cases C with
        | eq _ _ => exact absurd (item_fst e) (fun e' => tag_ne e' rfl)
        | ne _ _ => exact absurd (item_fst e) (fun e' => tag_ne e' rfl)
        | and _ _ => exact absurd (item_fst e) (fun e' => tag_ne e' rfl)
        | or _ _ => exact hpos.elim
        | all A1 =>
          have hA : A = dual A1 := congrArg fstF (item_fst e)
          subst hA
          have dI := ih hrk _ (sub_push h _) (weaken dC (swap2' _ _ _))
          have dA := inv_all A1 ρ' n dC Γ (fun _ m => m)
          have hr := Nat.lt_of_lt_of_le (Nat.lt_succ_self (rk A1)) hrk
          exact .cut A1 (cons n ρ') α (add α β1) hr dA dI (lt_add_of_lt h1) (add_mono α _ _ h1)
        | ex _ => exact hpos.elim)
      (fun m' => .ex A ρ' n (add α β1) m' (ih hrk _ (sub_push h _) (weaken dC (swap2' _ _ _))) (add_mono α _ _ h1))
  | cut C' ρ' β1 β2 hr d1 d2 h1 h2 ih1 ih2 =>
    intro Γ h dC
    exact .cut C' ρ' (add α β1) (add α β2) hr
      (ih1 hrk _ (sub_push h _) (weaken dC (swap2' _ _ _))) (ih2 hrk _ (sub_push h _) (weaken dC (swap2' _ _ _)))
      (add_mono α _ _ h1) (add_mono α _ _ h2)

/-! ## elimination and consistency -/

theorem dual_dual : (A : Fm) → dual (dual A) = A
  | .eq _ _ => rfl
  | .ne _ _ => rfl
  | .and a b => by show Fm.and (dual (dual a)) (dual (dual b)) = _; rw [dual_dual a, dual_dual b]
  | .or a b => by show Fm.or (dual (dual a)) (dual (dual b)) = _; rw [dual_dual a, dual_dual b]
  | .all a => congrArg Fm.all (dual_dual a)
  | .ex a => congrArg Fm.ex (dual_dual a)

def w (α : ON) : ON := .oadd α 0 .zero

/-- the elimination lemma: cuts of rank r are removed at the price ω^α -/
theorem elim {α r' Γ} (d : Der α r' Γ) : ∀ r, r' = r + 1 → Der (w α) r Γ := by
  induction d with
  | ax A ρ m t => exact fun _ _ => .ax A ρ m t
  | and A B ρ β γ m _ _ h1 h2 ih1 ih2 =>
    exact fun r hr => .and A B ρ (w β) (w γ) m (ih1 r hr) (ih2 r hr) (lt_of_exp h1) (lt_of_exp h2)
  | orL A B ρ β m _ h1 ih => exact fun r hr => .orL A B ρ (w β) m (ih r hr) (lt_of_exp h1)
  | orR A B ρ β m _ h1 ih => exact fun r hr => .orR A B ρ (w β) m (ih r hr) (lt_of_exp h1)
  | all A ρ β m _ h1 ih => exact fun r hr => .all A ρ (fun n => w (β n)) m (fun n => ih n r hr) (fun n => lt_of_exp (h1 n))
  | ex A ρ n β m _ h1 ih => exact fun r hr => .ex A ρ n (w β) m (ih r hr) (lt_of_exp h1)
  | @cut α' r'' Γ' C ρ β γ hrk _ _ h1 h2 ih1 ih2 =>
    intro r hr
    have hle : rk C ≤ r := Nat.le_of_lt_succ (by show rk C < r + 1; rw [← hr]; exact hrk)
    have d1 := ih1 r hr
    have d2 := ih2 r hr
    cases C with
    | eq s u => exact raise (red (.eq s u) ρ trivial r hle (w β) d2 Γ' (fun _ m => m) d1) (omega_add_lt h1 h2)
    | ne s u => exact raise (red (.ne s u) ρ trivial r hle (w β) d2 Γ' (fun _ m => m) d1) (omega_add_lt h1 h2)
    | and A B => exact raise (red (.and A B) ρ trivial r hle (w β) d2 Γ' (fun _ m => m) d1) (omega_add_lt h1 h2)
    | all A => exact raise (red (.all A) ρ trivial r hle (w β) d2 Γ' (fun _ m => m) d1) (omega_add_lt h1 h2)
    | or A B =>
      have d1' : Der (w β) r ((dual (dual (.or A B)), ρ) :: Γ') := by rw [dual_dual]; exact d1
      have hle' : rk (dual (.or A B)) ≤ r := by rw [rk_dual]; exact hle
      exact raise (red (dual (.or A B)) ρ trivial r hle' (w γ) d1' Γ' (fun _ m => m) d2) (omega_add_lt h2 h1)
    | ex A =>
      have d1' : Der (w β) r ((dual (dual (.ex A)), ρ) :: Γ') := by rw [dual_dual]; exact d1
      have hle' : rk (dual (.ex A)) ≤ r := by rw [rk_dual]; exact hle
      exact raise (red (dual (.ex A)) ρ trivial r hle' (w γ) d1' Γ' (fun _ m => m) d2) (omega_add_lt h2 h1)

/-- iterated ω-exponentials: the heights stay below ε₀ -/
def tw : Nat → ON → ON
  | 0, α => α
  | k + 1, α => tw k (w α)

/-- full cut elimination -/
theorem cut_elim : (r : Nat) → ∀ {α Γ}, Der α r Γ → Der (tw r α) 0 Γ
  | 0, _, _, d => d
  | r + 1, _, _, d => cut_elim r (elim d r rfl)

/-- consistency of Z∞: 0 = 1 is not derivable, with any cuts and any height -/
theorem consistent (α : ON) (r : Nat) (ρ : Nat → Nat) : ¬ Der α r [(.eq .zero (.succ .zero), ρ)] :=
  fun d => no_cutfree_false _ ρ (cut_elim r d)

end Zinf

end Found
#print axioms Found.Zinf.inv_andL
#print axioms Found.Zinf.inv_all
#print axioms Found.Zinf.del_false
#print axioms Found.Zinf.red
#print axioms Found.Zinf.elim
#print axioms Found.Zinf.cut_elim
#print axioms Found.Zinf.consistent
#print axioms Found.Zinf.rk_dual
#print axioms Found.Zinf.sub_cons
#print axioms Found.Zinf.weaken
#print axioms Found.Zinf.raise
#print axioms Found.Zinf.cutfree_consistent'
#print axioms Found.Zinf.cutfree_consistent
#print axioms Found.Zinf.no_cutfree_false
#print axioms Found.Zinf.beqN_refl
#print axioms Found.Zinf.tag_ne
#print axioms Found.Zinf.item_fst
#print axioms Found.Zinf.item_snd
#print axioms Found.Zinf.swap2'
#print axioms Found.Zinf.mem_cons'
#print axioms Found.Zinf.swap2
#print axioms Found.Zinf.dup1
#print axioms Found.Zinf.sub_push
#print axioms Found.Zinf.fix_order
#print axioms Found.Zinf.inv_gen
#print axioms Found.Zinf.and_ne_or
#print axioms Found.Zinf.ex_ne_and
#print axioms Found.Zinf.or_ne_all
#print axioms Found.Zinf.ex_ne_all
#print axioms Found.Zinf.inv_andR
#print axioms Found.Zinf.not_atom_of
#print axioms Found.Zinf.add_zero_r
#print axioms Found.Zinf.raise_add
#print axioms Found.Zinf.lt_add_of_lt
#print axioms Found.Zinf.dual_and
#print axioms Found.Zinf.dual_all
#print axioms Found.Zinf.dual_dual
