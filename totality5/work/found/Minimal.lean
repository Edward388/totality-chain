/-
  T65. found/Minimal — minimal and intuitionistic propositional logic.

  * One natural deduction system `PD I`, with ex falso exactly when `I = true`:
    `PD false` = minimal logic, `PD true` = intuitionistic logic.
  * Condition in the frame: both are sound in every Heyting algebra (T63);
    minimal logic interprets ⊥ by an arbitrary element, intuitionistic logic
    by the least element.
  * Translation: Γ ⊢_int φ  ⟺  Γ ∪ {⊥ → p | p atom} ⊢_min φ.
  * Separations: minimal ⊬ ⊥ → p (⊥ read as True in Ω);
    intuitionistic ⊬ p ∨ ¬p and ⊬ ¬¬p → p (three-element Heyting algebra).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Topos


universe u

namespace Found

namespace Prp

inductive Form where
  | var : Nat → Form
  | bot : Form
  | and : Form → Form → Form
  | or : Form → Form → Form
  | imp : Form → Form → Form

def neg (a : Form) : Form := .imp a .bot

def ext (Γ : Form → Prop) (a : Form) : Form → Prop := fun x => x = a ∨ Γ x

inductive PD (I : Bool) : (Form → Prop) → Form → Prop where
  | hyp {Γ a} : Γ a → PD I Γ a
  | botE {Γ a} : I = true → PD I Γ .bot → PD I Γ a
  | andI {Γ a b} : PD I Γ a → PD I Γ b → PD I Γ (.and a b)
  | andE1 {Γ a b} : PD I Γ (.and a b) → PD I Γ a
  | andE2 {Γ a b} : PD I Γ (.and a b) → PD I Γ b
  | orI1 {Γ a b} : PD I Γ a → PD I Γ (.or a b)
  | orI2 {Γ a b} : PD I Γ b → PD I Γ (.or a b)
  | orE {Γ a b c} : PD I Γ (.or a b) → PD I (ext Γ a) c → PD I (ext Γ b) c → PD I Γ c
  | impI {Γ a b} : PD I (ext Γ a) b → PD I Γ (.imp a b)
  | impE {Γ a b} : PD I Γ (.imp a b) → PD I Γ a → PD I Γ b

/-! ## Structural facts -/

theorem ext_mono {Γ Δ : Form → Prop} (h : ∀ x, Γ x → Δ x) (a : Form) :
    ∀ x, ext Γ a x → ext Δ a x :=
  fun x e => e.elim Or.inl (fun g => Or.inr (h x g))

theorem mono {I : Bool} {Γ : Form → Prop} {φ : Form} (d : PD I Γ φ) :
    ∀ {Δ : Form → Prop}, (∀ x, Γ x → Δ x) → PD I Δ φ := by
  induction d with
  | hyp g => exact fun h => .hyp (h _ g)
  | botE e _ ih => exact fun h => .botE e (ih h)
  | andI _ _ iha ihb => exact fun h => .andI (iha h) (ihb h)
  | andE1 _ ih => exact fun h => .andE1 (ih h)
  | andE2 _ ih => exact fun h => .andE2 (ih h)
  | orI1 _ ih => exact fun h => .orI1 (ih h)
  | orI2 _ ih => exact fun h => .orI2 (ih h)
  | orE _ _ _ ih iha ihb => exact fun h => .orE (ih h) (iha (ext_mono h _)) (ihb (ext_mono h _))
  | impI _ ih => exact fun h => .impI (ih (ext_mono h _))
  | impE _ _ ihf iha => exact fun h => .impE (ihf h) (iha h)

/-- cut: derivable hypotheses can be discharged -/
theorem cut {I : Bool} {Δ : Form → Prop} {φ : Form} (d : PD I Δ φ) :
    ∀ {Γ : Form → Prop}, (∀ x, Δ x → PD I Γ x) → PD I Γ φ := by
  induction d with
  | hyp g => exact fun h => h _ g
  | botE e _ ih => exact fun h => .botE e (ih h)
  | andI _ _ iha ihb => exact fun h => .andI (iha h) (ihb h)
  | andE1 _ ih => exact fun h => .andE1 (ih h)
  | andE2 _ ih => exact fun h => .andE2 (ih h)
  | orI1 _ ih => exact fun h => .orI1 (ih h)
  | orI2 _ ih => exact fun h => .orI2 (ih h)
  | @orE _ a b _ _ _ _ ih iha ihb =>
    exact fun {Γ} h => .orE (ih h)
      (iha (Γ := ext Γ a) (fun x e => e.elim (fun q => q ▸ .hyp (Or.inl rfl))
        (fun g => mono (h x g) (fun _ k => Or.inr k))))
      (ihb (Γ := ext Γ b) (fun x e => e.elim (fun q => q ▸ .hyp (Or.inl rfl))
        (fun g => mono (h x g) (fun _ k => Or.inr k))))
  | @impI _ a _ _ ih =>
    exact fun {Γ} h => .impI (ih (Γ := ext Γ a) (fun x e => e.elim (fun q => q ▸ .hyp (Or.inl rfl))
        (fun g => mono (h x g) (fun _ k => Or.inr k))))
  | impE _ _ ihf iha => exact fun h => .impE (ihf h) (iha h)

/-- minimal derivations are intuitionistic derivations -/
theorem min_to_int {Γ : Form → Prop} {φ : Form} (d : PD false Γ φ) : PD true Γ φ := by
  induction d with
  | hyp g => exact .hyp g
  | botE e _ _ => exact Bool.noConfusion e
  | andI _ _ iha ihb => exact .andI iha ihb
  | andE1 _ ih => exact .andE1 ih
  | andE2 _ ih => exact .andE2 ih
  | orI1 _ ih => exact .orI1 ih
  | orI2 _ ih => exact .orI2 ih
  | orE _ _ _ ih iha ihb => exact .orE ih iha ihb
  | impI _ ih => exact .impI ih
  | impE _ _ ihf iha => exact .impE ihf iha

/-! ## Translation: intuitionistic = minimal + atomic ex falso -/

def EFQ (Γ : Form → Prop) : Form → Prop := fun x => Γ x ∨ ∃ n, x = .imp .bot (.var n)

def HasEFQ (Δ : Form → Prop) : Prop := ∀ n, Δ (.imp .bot (.var n))

theorem hasEFQ_ext {Δ : Form → Prop} (h : HasEFQ Δ) (a : Form) : HasEFQ (ext Δ a) :=
  fun n => Or.inr (h n)

theorem here {Δ : Form → Prop} {a : Form} : PD false (ext Δ a) a := .hyp (Or.inl rfl)

theorem efq_all : (ψ : Form) → ∀ {Δ : Form → Prop}, HasEFQ Δ → PD false Δ (.imp .bot ψ)
  | .var n, _, h => .hyp (h n)
  | .bot, _, _ => .impI here
  | .and a b, _, h =>
    .impI (.andI (.impE (efq_all a (hasEFQ_ext h _)) here) (.impE (efq_all b (hasEFQ_ext h _)) here))
  | .or a _, _, h => .impI (.orI1 (.impE (efq_all a (hasEFQ_ext h _)) here))
  | .imp _ b, _, h =>
    .impI (.impI (.impE (efq_all b (hasEFQ_ext (hasEFQ_ext h _) _)) (.hyp (Or.inr (Or.inl rfl)))))

theorem int_to_min {Γ : Form → Prop} {φ : Form} (d : PD true Γ φ) :
    ∀ {Δ : Form → Prop}, (∀ x, Γ x → Δ x) → HasEFQ Δ → PD false Δ φ := by
  induction d with
  | hyp g => exact fun h _ => .hyp (h _ g)
  | @botE _ a _ _ ih => exact fun h e => .impE (efq_all a e) (ih h e)
  | andI _ _ iha ihb => exact fun h e => .andI (iha h e) (ihb h e)
  | andE1 _ ih => exact fun h e => .andE1 (ih h e)
  | andE2 _ ih => exact fun h e => .andE2 (ih h e)
  | orI1 _ ih => exact fun h e => .orI1 (ih h e)
  | orI2 _ ih => exact fun h e => .orI2 (ih h e)
  | orE _ _ _ ih iha ihb =>
    exact fun h e => .orE (ih h e) (iha (ext_mono h _) (hasEFQ_ext e _)) (ihb (ext_mono h _) (hasEFQ_ext e _))
  | impI _ ih => exact fun h e => .impI (ih (ext_mono h _) (hasEFQ_ext e _))
  | impE _ _ ihf iha => exact fun h e => .impE (ihf h e) (iha h e)

/-- Γ ⊢_int φ ⟺ Γ ∪ EFQ ⊢_min φ -/
theorem int_iff_min_efq (Γ : Form → Prop) (φ : Form) :
    PD true Γ φ ↔ PD false (EFQ Γ) φ :=
  ⟨fun d => int_to_min d (fun _ g => Or.inl g) (fun n => Or.inr ⟨n, rfl⟩),
   fun d => cut (min_to_int d) (fun _ e => e.elim (fun g => .hyp g)
     (fun ⟨_, q⟩ => q ▸ .impI (.botE rfl here_i)))⟩
where
  here_i {Δ : Form → Prop} {a : Form} : PD true (ext Δ a) a := .hyp (Or.inl rfl)

/-! ## Heyting semantics -/

section Sem
variable (H : HA.{u})

theorem distrib (c a b : H.car) :
    H.le (H.meet c (H.join a b)) (H.join (H.meet c a) (H.meet c b)) := by
  have ha : H.le a (H.imp c (H.join (H.meet c a) (H.meet c b))) :=
    H.imp_adj.mp (H.le_trans (H.meet_univ (H.meet_r _ _) (H.meet_l _ _)) (H.join_l _ _))
  have hb : H.le b (H.imp c (H.join (H.meet c a) (H.meet c b))) :=
    H.imp_adj.mp (H.le_trans (H.meet_univ (H.meet_r _ _) (H.meet_l _ _)) (H.join_r _ _))
  exact H.le_trans (H.meet_univ (H.meet_r _ _) (H.meet_l _ _)) (H.imp_adj.mpr (H.join_univ ha hb))

def interp (v : Nat → H.car) (f : H.car) : Form → H.car
  | .var n => v n
  | .bot => f
  | .and a b => H.meet (interp v f a) (interp v f b)
  | .or a b => H.join (interp v f a) (interp v f b)
  | .imp a b => H.imp (interp v f a) (interp v f b)

/-- soundness in any Heyting algebra; ⊥ is read as `f`, which must be least
  when ex falso is allowed -/
theorem soundness {I : Bool} {Γ : Form → Prop} {φ : Form} (d : PD I Γ φ)
    (v : Nat → H.car) (f : H.car) (hf : I = true → ∀ x, H.le f x) :
    ∀ c, (∀ ψ, Γ ψ → H.le c (interp H v f ψ)) → H.le c (interp H v f φ) := by
  induction d with
  | hyp g => exact fun c h => h _ g
  | botE e _ ih => exact fun c h => H.le_trans (ih c h) (hf e _)
  | andI _ _ iha ihb => exact fun c h => H.meet_univ (iha c h) (ihb c h)
  | andE1 _ ih => exact fun c h => H.le_trans (ih c h) (H.meet_l _ _)
  | andE2 _ ih => exact fun c h => H.le_trans (ih c h) (H.meet_r _ _)
  | orI1 _ ih => exact fun c h => H.le_trans (ih c h) (H.join_l _ _)
  | orI2 _ ih => exact fun c h => H.le_trans (ih c h) (H.join_r _ _)
  | @orE _ a b _ _ _ _ ih iha ihb =>
    exact fun c h =>
      have ka := iha (H.meet c (interp H v f a)) (fun ψ e => by
        cases e with
        | inl q => cases q; exact H.meet_r _ _
        | inr g => exact H.le_trans (H.meet_l _ _) (h ψ g))
      have kb := ihb (H.meet c (interp H v f b)) (fun ψ e => by
        cases e with
        | inl q => cases q; exact H.meet_r _ _
        | inr g => exact H.le_trans (H.meet_l _ _) (h ψ g))
      H.le_trans (H.meet_univ (H.le_refl c) (ih c h))
        (H.le_trans (distrib H _ _ _) (H.join_univ ka kb))
  | @impI _ a _ _ ih =>
    exact fun c h => H.imp_adj.mp (ih (H.meet c (interp H v f a)) (fun ψ e => by
        cases e with
        | inl q => cases q; exact H.meet_r _ _
        | inr g => exact H.le_trans (H.meet_l _ _) (h ψ g)))
  | impE _ _ ihf iha => exact fun c h => H.imp_elim (ihf c h) (iha c h)

/-- a theorem (no hypotheses) is valued top -/
theorem valid {I : Bool} {φ : Form} (d : PD I (fun _ => False) φ)
    (v : Nat → H.car) (f : H.car) (hf : I = true → ∀ x, H.le f x) :
    H.le H.top (interp H v f φ) :=
  soundness H d v f hf H.top (fun _ g => g.elim)

end Sem

/-! ## Separations -/

/-- minimal logic does not prove ⊥ → p: read ⊥ as True, p as False in Ω -/
theorem min_not_efq : ¬ PD false (fun _ => False) (.imp .bot (.var 0)) :=
  fun d => valid OmegaHA d (fun _ => False) True (fun e => Bool.noConfusion e) trivial trivial

/-- the three-element Heyting algebra 0 < ½ < 1 -/
inductive Three where
  | z : Three
  | h : Three
  | o : Three

namespace Three

def le : Three → Three → Prop
  | z, z => True
  | z, h => True
  | z, o => True
  | h, z => False
  | h, h => True
  | h, o => True
  | o, z => False
  | o, h => False
  | o, o => True

def meet : Three → Three → Three
  | z, z => z
  | z, h => z
  | z, o => z
  | h, z => z
  | h, h => h
  | h, o => h
  | o, z => z
  | o, h => h
  | o, o => o

def join : Three → Three → Three
  | z, z => z
  | z, h => h
  | z, o => o
  | h, z => h
  | h, h => h
  | h, o => o
  | o, z => o
  | o, h => o
  | o, o => o

def imp : Three → Three → Three
  | z, z => o
  | z, h => o
  | z, o => o
  | h, z => z
  | h, h => o
  | h, o => o
  | o, z => z
  | o, h => h
  | o, o => o

def HA3 : HA.{0} where
  car := Three
  le := le
  le_refl a := by cases a <;> exact trivial
  le_trans {a b c} := by
    cases a <;> cases b <;> cases c <;> intro p q <;> first | exact trivial | exact p.elim | exact q.elim
  top := o
  bot := z
  meet := meet
  join := join
  imp := imp
  le_top a := by cases a <;> exact trivial
  bot_le a := by cases a <;> exact trivial
  meet_l a b := by cases a <;> cases b <;> exact trivial
  meet_r a b := by cases a <;> cases b <;> exact trivial
  meet_univ {a b c} := by
    cases a <;> cases b <;> cases c <;> intro p q <;> first | exact trivial | exact p.elim | exact q.elim
  join_l a b := by cases a <;> cases b <;> exact trivial
  join_r a b := by cases a <;> cases b <;> exact trivial
  join_univ {a b c} := by
    cases a <;> cases b <;> cases c <;> intro p q <;> first | exact trivial | exact p.elim | exact q.elim
  imp_adj {a b c} := by
    cases a <;> cases b <;> cases c <;>
      exact ⟨fun p => p, fun p => p⟩

end Three

/-- intuitionistic logic does not prove p ∨ ¬p -/
theorem int_not_lem : ¬ PD true (fun _ => False) (.or (.var 0) (neg (.var 0))) :=
  fun d => valid Three.HA3 d (fun _ => Three.h) Three.z (fun _ x => by cases x <;> exact trivial)

/-- intuitionistic logic does not prove ¬¬p → p -/
theorem int_not_dne : ¬ PD true (fun _ => False) (.imp (neg (neg (.var 0))) (.var 0)) :=
  fun d => valid Three.HA3 d (fun _ => Three.h) Three.z (fun _ x => by cases x <;> exact trivial)

end Prp

end Found

#print axioms Found.Prp.mono
#print axioms Found.Prp.cut
#print axioms Found.Prp.min_to_int
#print axioms Found.Prp.efq_all
#print axioms Found.Prp.int_to_min
#print axioms Found.Prp.int_iff_min_efq
#print axioms Found.Prp.distrib
#print axioms Found.Prp.soundness
#print axioms Found.Prp.valid
#print axioms Found.Prp.min_not_efq
#print axioms Found.Prp.Three.HA3
#print axioms Found.Prp.int_not_lem
#print axioms Found.Prp.int_not_dne
#print axioms Found.Prp.ext_mono
#print axioms Found.Prp.hasEFQ_ext
#print axioms Found.Prp.here
