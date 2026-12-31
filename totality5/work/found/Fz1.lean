/-
  T89 (Friedman), part 6. found/Fz1 — reasoning inside a model of ZF
  without extensionality (the theory ZFE of found/DNeg2): definable
  predicates (closed under ∈-atoms, connectives, quantifiers, renaming) and
  the axioms read semantically: separation, collection, ∈-induction
  (schemes for definable predicates with parameters), pairing, union, weak
  power set and infinity in their weak forms.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.DNeg5

namespace Found

namespace FZ

open FO FOCT NBGc DN

structure EM where
  D : Type
  R : Nat → List D → Prop
  ax : ∀ φ, ZFE φ → ∀ v : Nat → D, Sat R φ v
  d0 : D

variable (M : EM)

abbrev In (x y : M.D) : Prop := mem M.R x y

/-- a definable predicate of valuations -/
def Def (P : (Nat → M.D) → Prop) : Prop := ∃ φ, L0 φ ∧ ∀ v, Sat M.R φ v ↔ P v

theorem def_mem (i j : Nat) : Def M (fun v => In M (v i) (v j)) := ⟨m i j, l0_m i j, fun _ => Iff.rfl⟩

theorem def_congr {P Q : (Nat → M.D) → Prop} (h : ∀ v, P v ↔ Q v) (hP : Def M P) : Def M Q :=
  match hP with
  | ⟨φ, hl, e⟩ => ⟨φ, hl, fun v => (e v).trans (h v)⟩

theorem def_and {P Q : (Nat → M.D) → Prop} (hP : Def M P) (hQ : Def M Q) : Def M (fun v => P v ∧ Q v) :=
  match hP, hQ with
  | ⟨φ, l1, e1⟩, ⟨ψ, l2, e2⟩ => ⟨.conj φ ψ, ⟨l1, l2⟩, fun v =>
    ⟨fun ⟨a, b⟩ => ⟨(e1 v).1 a, (e2 v).1 b⟩, fun ⟨a, b⟩ => ⟨(e1 v).2 a, (e2 v).2 b⟩⟩⟩

theorem def_or {P Q : (Nat → M.D) → Prop} (hP : Def M P) (hQ : Def M Q) : Def M (fun v => P v ∨ Q v) :=
  match hP, hQ with
  | ⟨φ, l1, e1⟩, ⟨ψ, l2, e2⟩ => ⟨.disj φ ψ, ⟨l1, l2⟩, fun v =>
    ⟨fun h => h.elim (fun a => .inl ((e1 v).1 a)) (fun b => .inr ((e2 v).1 b)),
     fun h => h.elim (fun a => .inl ((e1 v).2 a)) (fun b => .inr ((e2 v).2 b))⟩⟩

theorem def_imp {P Q : (Nat → M.D) → Prop} (hP : Def M P) (hQ : Def M Q) : Def M (fun v => P v → Q v) :=
  match hP, hQ with
  | ⟨φ, l1, e1⟩, ⟨ψ, l2, e2⟩ => ⟨.imp φ ψ, ⟨l1, l2⟩, fun v =>
    ⟨fun h a => (e2 v).1 (h ((e1 v).2 a)), fun h a => (e2 v).2 (h ((e1 v).1 a))⟩⟩

theorem def_false : Def M (fun _ => False) := ⟨.bot, trivial, fun _ => Iff.rfl⟩

theorem def_true : Def M (fun _ => True) :=
  ⟨.imp .bot .bot, ⟨trivial, trivial⟩, fun _ => ⟨fun _ => trivial, fun _ h => h⟩⟩

theorem def_not {P : (Nat → M.D) → Prop} (hP : Def M P) : Def M (fun v => ¬ P v) := def_imp M hP (def_false M)

theorem def_iff {P Q : (Nat → M.D) → Prop} (hP : Def M P) (hQ : Def M Q) : Def M (fun v => P v ↔ Q v) :=
  def_congr M (fun _ => ⟨fun ⟨a, b⟩ => ⟨a, b⟩, fun h => ⟨h.1, h.2⟩⟩) (def_and M (def_imp M hP hQ) (def_imp M hQ hP))

theorem def_all {P : (Nat → M.D) → Prop} (hP : Def M P) : Def M (fun v => ∀ d, P (ext v d)) :=
  match hP with
  | ⟨φ, l, e⟩ => ⟨.all φ, l, fun v => ⟨fun h d => (e (ext v d)).1 (h d), fun h d => (e (ext v d)).2 (h d)⟩⟩

theorem def_ex {P : (Nat → M.D) → Prop} (hP : Def M P) : Def M (fun v => ∃ d, P (ext v d)) :=
  match hP with
  | ⟨φ, l, e⟩ => ⟨.ex φ, l, fun v => ⟨fun ⟨d, h⟩ => ⟨d, (e (ext v d)).1 h⟩, fun ⟨d, h⟩ => ⟨d, (e (ext v d)).2 h⟩⟩⟩

theorem def_ren (σ : Nat → Nat) {P : (Nat → M.D) → Prop} (hP : Def M P) : Def M (fun v => P (fun n => v (σ n))) :=
  match hP with
  | ⟨φ, l, e⟩ => ⟨ren σ φ, l0_ren σ φ l, fun v => (sat_ren M.R φ σ v).trans (e _)⟩

/-- definable predicates respect pointwise equality of valuations -/
theorem def_pw {P : (Nat → M.D) → Prop} (hP : Def M P) {v w : Nat → M.D} (h : ∀ n, v n = w n) (hv : P v) : P w :=
  match hP with
  | ⟨φ, _, e⟩ => (e w).1 ((sat_ext M.R φ h).1 ((e v).2 hv))

/-! ## the axioms -/

theorem sepE {P : (Nat → M.D) → Prop} (hP : Def M P) (v : Nat → M.D) (a : M.D) :
    ∃ b, ∀ x, In M x b ↔ In M x a ∧ P (ext v x) :=
  match hP with
  | ⟨θ, l, e⟩ =>
    match M.ax (sepAx θ) (.inr (.inl ⟨θ, l, rfl⟩)) v a with
    | ⟨b, hb⟩ => ⟨b, fun x =>
      have hx := hb x
      have tr : Sat M.R (ren (keep 1 2) θ) (ext (ext (ext v a) b) x) ↔ P (ext v x) :=
        (sat_ren M.R θ _ _).trans ((sat_ext M.R θ (v := fun n => ext (ext (ext v a) b) x (keep 1 2 n)) (w := ext v x) (fun n => match n with
          | 0 => rfl
          | _ + 1 => rfl)).trans (e _))
      ⟨fun h => ⟨(hx.1 h).1, tr.1 (hx.1 h).2⟩, fun ⟨h1, h2⟩ => hx.2 ⟨h1, tr.2 h2⟩⟩⟩

theorem collE {P : (Nat → M.D) → Prop} (hP : Def M P) (v : Nat → M.D) (a : M.D) :
    ∃ b, ∀ x, In M x a → (∃ y, P (ext (ext v x) y)) → ∃ y, In M y b ∧ P (ext (ext v x) y) :=
  match hP with
  | ⟨θ, l, e⟩ =>
    match M.ax (collAx θ) (.inr (.inr (.inl ⟨θ, l, rfl⟩))) v a with
    | ⟨b, hb⟩ => ⟨b, fun x hx hy =>
      have tr : ∀ y, Sat M.R (ren (keep 2 2) θ) (ext (ext (ext (ext v a) b) x) y) ↔ P (ext (ext v x) y) := fun y =>
        (sat_ren M.R θ _ _).trans ((sat_ext M.R θ (v := fun n => ext (ext (ext (ext v a) b) x) y (keep 2 2 n)) (w := ext (ext v x) y) (fun n => match n with
          | 0 => rfl
          | 1 => rfl
          | _ + 2 => rfl)).trans (e _))
      match hb x hx (match hy with | ⟨y, h⟩ => ⟨y, (tr y).2 h⟩) with
      | ⟨y, h1, h2⟩ => ⟨y, h1, (tr y).1 h2⟩⟩

theorem indE {P : (Nat → M.D) → Prop} (hP : Def M P) (v : Nat → M.D)
    (h : ∀ x, (∀ y, In M y x → P (ext v y)) → P (ext v x)) : ∀ x, P (ext v x) :=
  match hP with
  | ⟨θ, l, e⟩ =>
    fun x => (e _).1 (M.ax (indAx θ) (.inl ⟨θ, l, rfl⟩) v (fun x hx => (e _).2 (h x (fun y hy =>
      (e _).1 ((sat_ext M.R θ (v := fun n => ext (ext v x) y (keep 1 1 n)) (w := ext v y) (fun n => match n with
        | 0 => rfl
        | _ + 1 => rfl)).1 ((sat_ren M.R θ _ _).1 (hx y hy)))))) x)

theorem pairE (a b : M.D) : ∃ c, In M a c ∧ In M b c := M.ax pairW (.inr (.inr (.inr (.inl rfl)))) (fun _ => M.d0) a b

theorem unionE (a : M.D) : ∃ b, ∀ x, In M x a → ∀ y, In M y x → In M y b :=
  M.ax unionW (.inr (.inr (.inr (.inr (.inl rfl))))) (fun _ => M.d0) a

theorem wpowE (a : M.D) : ∃ b, ∀ x, ∃ y, In M y b ∧ ∀ z, In M z y ↔ In M z a ∧ In M z x :=
  match M.ax wpowAx (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) (fun _ => M.d0) a with
  | ⟨b, hb⟩ => ⟨b, fun x => match hb x with
    | ⟨y, h1, h2⟩ => ⟨y, h1, fun z => ⟨fun h => (h2 z).1 h, fun h => (h2 z).2 h⟩⟩⟩

theorem infE : ∃ w, (∃ e, In M e w ∧ ∀ s, In M s e → False) ∧
    ∀ x, In M x w → ∃ y, In M y w ∧ In M x y ∧ (∀ s, In M s x → In M s y) ∧
      ∀ s, In M s y → In M s x ∨ ∀ z, In M z s ↔ In M z x :=
  match M.ax infW (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))) (fun _ => M.d0) with
  | ⟨w, ⟨e, he, hne⟩, hs⟩ => ⟨w, ⟨e, he, hne⟩, fun x hx => match hs x hx with
    | ⟨y, hy, hxy, hsub, hback⟩ => ⟨y, hy, hxy, hsub, fun s hsy => (hback s hsy).elim .inl
        (fun c => .inr (fun z => ⟨(c z).1, (c z).2⟩))⟩⟩

end FZ

end Found

#print axioms Found.FZ.def_pw
#print axioms Found.FZ.sepE
#print axioms Found.FZ.collE
#print axioms Found.FZ.indE
#print axioms Found.FZ.pairE
#print axioms Found.FZ.unionE
#print axioms Found.FZ.wpowE
#print axioms Found.FZ.infE
#print axioms Found.FZ.def_mem
#print axioms Found.FZ.def_congr
#print axioms Found.FZ.def_and
#print axioms Found.FZ.def_or
#print axioms Found.FZ.def_imp
#print axioms Found.FZ.def_false
#print axioms Found.FZ.def_true
#print axioms Found.FZ.def_not
#print axioms Found.FZ.def_iff
#print axioms Found.FZ.def_all
#print axioms Found.FZ.def_ex
#print axioms Found.FZ.def_ren
