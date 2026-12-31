/-
  T79 line, part 1. found/SN — strong normalization of the simply typed
  λ-calculus (Tait), on the scoped de Bruijn terms of found/Lambda.
  Part 1: inversion of β-steps (through projection functions, no `cases`
  on constructor-indexed steps), β under renaming and its reflection, and
  strong normalizability (Acc of the converse step relation) under renaming.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Lambda

namespace Found

namespace SN

open UL

def tagT {n : List Unit} : T n → Nat
  | .var _ => 0
  | .app _ _ => 1
  | .lam _ => 2

def appFn {n : List Unit} : T n → T n
  | .var x => .var x
  | .app a _ => a
  | .lam t => .lam t

def appArg {n : List Unit} : T n → T n
  | .var x => .var x
  | .app _ b => b
  | .lam t => .lam t

def lamBody {n : List Unit} : T n → T (() :: n)
  | .var x => .var (.s x)
  | .app a b => ren V.s (.app a b)
  | .lam t => t

theorem beqN_refl : (n : Nat) → Nat.beq n n = true
  | 0 => rfl
  | n + 1 => beqN_refl n

theorem tag_ne {n : List Unit} {s t : T n} (e : s = t) (h : Nat.beq (tagT s) (tagT t) = false) : False :=
  Bool.noConfusion (h.symm.trans ((congrArg (fun x => Nat.beq (tagT x) (tagT t)) e).trans (beqN_refl _)))

/-- inversion of a step from an application -/
theorem beta_app_inv {n : List Unit} {s v : T n} (h : Beta s v) : ∀ a b, s = .app a b →
    (∃ a', Beta a a' ∧ v = .app a' b) ∨ (∃ b', Beta b b' ∧ v = .app a b') ∨ (∃ t, a = .lam t ∧ v = inst t b) := by
  induction h with
  | beta t u =>
    intro a b e
    have ea : T.lam t = a := congrArg appFn e
    have eb : u = b := congrArg appArg e
    subst ea eb
    exact Or.inr (Or.inr ⟨t, rfl, rfl⟩)
  | appL b0 hstep _ =>
    intro a b e
    have ea := congrArg appFn e
    have eb := congrArg appArg e
    subst ea eb
    exact Or.inl ⟨_, hstep, rfl⟩
  | appR a0 hstep _ =>
    intro a b e
    have ea := congrArg appFn e
    have eb := congrArg appArg e
    subst ea eb
    exact Or.inr (Or.inl ⟨_, hstep, rfl⟩)
  | lam _ _ => intro a b e; exact (tag_ne e rfl).elim

/-- inversion of a step from an abstraction -/
theorem beta_lam_inv {n : List Unit} {s v : T n} (h : Beta s v) : ∀ t, s = .lam t → ∃ t', Beta t t' ∧ v = .lam t' := by
  induction h with
  | beta _ _ => intro t e; exact (tag_ne e rfl).elim
  | appL _ _ _ => intro t e; exact (tag_ne e rfl).elim
  | appR _ _ _ => intro t e; exact (tag_ne e rfl).elim
  | lam hstep _ =>
    intro t e
    have et := congrArg lamBody e
    subst et
    exact ⟨_, hstep, rfl⟩

theorem beta_var {n : List Unit} {s v : T n} (h : Beta s v) : ∀ x, s ≠ .var x := by
  induction h with
  | beta _ _ => exact fun x e => tag_ne e rfl
  | appL _ _ _ => exact fun x e => tag_ne e rfl
  | appR _ _ _ => exact fun x e => tag_ne e rfl
  | lam _ _ => exact fun x e => tag_ne e rfl

/-- β is preserved by renaming -/
theorem beta_ren {m : List Unit} {t t' : T m} (h : Beta t t') : ∀ {n : List Unit} (r : V m → V n), Beta (ren r t) (ren r t') := by
  induction h with
  | beta t u => exact fun r => by rw [ren_inst]; exact .beta _ _
  | appL b _ ih => exact fun r => .appL _ (ih r)
  | appR a _ ih => exact fun r => .appR _ (ih r)
  | lam _ ih => exact fun r => .lam (ih (lift r))

/-- and reflected by renaming -/
theorem ren_reflect {m : List Unit} : (t : T m) → ∀ {n : List Unit} (r : V m → V n) (v : T n),
    Beta (ren r t) v → ∃ t', Beta t t' ∧ v = ren r t'
  | .var x, _, r, v, h => (beta_var h (r x) rfl).elim
  | .app a b, _, r, v, h => by
    rcases beta_app_inv h (ren r a) (ren r b) rfl with ⟨a', ha, e⟩ | ⟨b', hb, e⟩ | ⟨t0, ea, e⟩
    · match ren_reflect a r a' ha with
      | ⟨a1, h1, e1⟩ => exact ⟨.app a1 b, .appL _ h1, by rw [e, e1]; rfl⟩
    · match ren_reflect b r b' hb with
      | ⟨b1, h1, e1⟩ => exact ⟨.app a b1, .appR _ h1, by rw [e, e1]; rfl⟩
    · cases a with
      | var x => exact (tag_ne ea rfl).elim
      | app _ _ => exact (tag_ne ea rfl).elim
      | lam a1 =>
        have et : ren (lift r) a1 = t0 := congrArg lamBody ea
        exact ⟨inst a1 b, .beta _ _, by rw [e, ← et, ← ren_inst]⟩
  | .lam t, _, r, v, h => by
    match beta_lam_inv h (ren (lift r) t) rfl with
    | ⟨t'', h1, e⟩ => match ren_reflect t (lift r) t'' h1 with
      | ⟨t1, h2, e2⟩ => exact ⟨.lam t1, .lam h2, by rw [e, e2]; rfl⟩

/-- strong normalizability -/
def SNt {n : List Unit} (t : T n) : Prop := Acc (fun x y : T n => Beta y x) t

theorem sn_ren {m : List Unit} {t : T m} (h : SNt t) : ∀ {n : List Unit} (r : V m → V n), SNt (ren r t) := by
  induction h with
  | intro t _ ih =>
    exact fun r => .intro _ (fun v hv => match ren_reflect t r v hv with
      | ⟨t', h1, e⟩ => e ▸ ih t' h1 r)

/-- strong normalizability pulls back along any step-preserving map -/
theorem sn_back {m n : List Unit} (f : T m → T n) (hf : ∀ {x y}, Beta x y → Beta (f x) (f y)) :
    ∀ y, SNt y → ∀ x, f x = y → SNt x := by
  intro y hy
  induction hy with
  | intro y _ ih =>
    intro x e
    exact .intro _ (fun x' hx' => ih (f x') (e ▸ hf hx') x' rfl)

theorem sn_appL {n : List Unit} {a b : T n} (h : SNt (.app a b)) : SNt a :=
  sn_back (fun x => T.app x b) (fun hs => .appL _ hs) _ h a rfl

theorem sn_unren {m n : List Unit} (r : V m → V n) {t : T m} (h : SNt (ren r t)) : SNt t :=
  sn_back (ren r) (fun hs => beta_ren hs r) _ h t rfl

/-! ## Part 2: substitution and steps -/

theorem tag_ren {m n : List Unit} (r : V m → V n) : (t : T m) → tagT (ren r t) = tagT t
  | .var _ => rfl
  | .app _ _ => rfl
  | .lam _ => rfl

theorem ren_id : {m : List Unit} → (t : T m) → ren (fun v => v) t = t
  | _, .var _ => rfl
  | _, .app a b => by show T.app _ _ = _; rw [ren_id a, ren_id b]
  | _, .lam t => by
    show T.lam (ren (lift fun v => v) t) = _
    rw [ren_ext t (r' := fun v => v) (fun v => match v with | .z => rfl | .s _ => rfl), ren_id t]

theorem beta_sub {m : List Unit} {t t' : T m} (h : Beta t t') :
    ∀ {n : List Unit} (σ : V m → T n), Beta (sub σ t) (sub σ t') := by
  induction h with
  | beta t u => exact fun σ => by rw [← sub_inst]; exact .beta _ _
  | appL b _ ih => exact fun σ => .appL _ (ih σ)
  | appR a _ ih => exact fun σ => .appR _ (ih σ)
  | lam _ ih => exact fun σ => .lam (ih (liftS σ))

theorem star_tr {n : List Unit} {a b c : T n} (h : Star Beta a b) (k : Star Beta b c) : Star Beta a c := h.trans' k

theorem star_ren' {m n : List Unit} (r : V m → V n) {a b : T m} (h : Star Beta a b) : Star Beta (ren r a) (ren r b) :=
  Star.map (ren r) (fun hs => beta_ren hs r) h

theorem star_sub' : {m : List Unit} → (t : T m) → ∀ {n : List Unit} {σ τ : V m → T n},
    (∀ v, Star Beta (σ v) (τ v)) → Star Beta (sub σ t) (sub τ t)
  | _, .var v, _, _, _, h => h v
  | _, .app a b, _, _, _, h => star_tr (Star.map (fun x => T.app x _) (fun hs => .appL _ hs) (star_sub' a h))
      (Star.map (T.app _) (fun hs => .appR _ hs) (star_sub' b h))
  | _, .lam t, _, _, _, h => Star.map T.lam (fun hs => .lam hs) (star_sub' t (fun v => match v with
      | .z => .refl _
      | .s w => star_ren' V.s (h w)))

/-! ## Part 3: types, reducibility, the CR properties -/

inductive Ty where
  | base : Ty
  | arr : Ty → Ty → Ty

def consT {n : List Unit} (A : Ty) (Γ : V n → Ty) : V (() :: n) → Ty
  | .z => A
  | .s x => Γ x

inductive Typed : {n : List Unit} → (V n → Ty) → T n → Ty → Prop where
  | var {n} {Γ : V n → Ty} (x : V n) : Typed Γ (.var x) (Γ x)
  | app {n} {Γ : V n → Ty} {f a : T n} {A B : Ty} : Typed Γ f (.arr A B) → Typed Γ a A → Typed Γ (.app f a) B
  | lam {n} {Γ : V n → Ty} {b : T (() :: n)} {A B : Ty} : Typed (consT A Γ) b B → Typed Γ (.lam b) (.arr A B)

/-- Tait's reducibility, Kripke-style along renamings -/
def Red : Ty → {n : List Unit} → T n → Prop
  | .base, _, t => SNt t
  | .arr A B, n, t => ∀ {m : List Unit} (r : V n → V m) (u : T m), Red A u → Red B (.app (ren r t) u)

def Ne {n : List Unit} (t : T n) : Prop := tagT t ≠ 2

theorem ne_app {n : List Unit} (a b : T n) : Ne (.app a b) := fun e =>
  Nat.noConfusion (Nat.succ.inj (e : (1 : Nat) = 2))

theorem ne_var {n : List Unit} (x : V n) : Ne (.var x) := fun e => Nat.noConfusion (e : (0 : Nat) = 2)

structure CR (A : Ty) : Prop where
  cr1 : ∀ {n} (t : T n), Red A t → SNt t
  cr2 : ∀ {n} (t t' : T n), Red A t → Beta t t' → Red A t'
  cr3 : ∀ {n} (t : T n), Ne t → (∀ t', Beta t t' → Red A t') → Red A t
  mono : ∀ {n m} (r : V n → V m) (t : T n), Red A t → Red A (ren r t)

theorem var_red {A : Ty} (h : CR A) {n : List Unit} (x : V n) : Red A (.var x) :=
  h.cr3 _ (ne_var x) (fun _ st => (beta_var st x rfl).elim)

theorem cr : (A : Ty) → CR A
  | .base => ⟨fun _ h => h, fun t t' h st => match h with | .intro _ k => k t' st,
      fun t _ h => .intro _ h, fun r t h => sn_ren h r⟩
  | .arr A B =>
    have hA := cr A
    have hB := cr B
    { cr1 := fun t h => by
        have h1 := hB.cr1 _ (h V.s (.var .z) (var_red hA .z))
        exact sn_unren V.s (sn_appL h1)
      cr2 := fun t t' h st => fun r u hu => hB.cr2 _ _ (h r u hu) (.appL _ (beta_ren st r))
      cr3 := fun t hne h => fun r u hu => by
        have hsn := hA.cr1 u hu
        induction hsn with
        | intro u _ ih =>
          refine hB.cr3 _ (ne_app _ _) (fun v st => ?_)
          rcases beta_app_inv st (ren r t) u rfl with ⟨a', ha, e⟩ | ⟨b', hb, e⟩ | ⟨t0, ea, _⟩
          · match ren_reflect t r a' ha with
            | ⟨t1, h1, e1⟩ => rw [e, e1]; exact h t1 h1 r u hu
          · rw [e]; exact ih b' hb (hA.cr2 _ _ hu hb)
          · exact (hne (by rw [← tag_ren r t, ea]; rfl)).elim
      mono := fun r t h => fun r' u hu => by
        rw [ren_ren]
        exact h (fun v => r' (r v)) u hu }

/-! ## Part 4: head expansion, the fundamental lemma, strong normalization -/

theorem red_star {B : Ty} (hB : CR B) {n : List Unit} {t t' : T n} (h : Star Beta t t') (r : Red B t) : Red B t' := by
  induction h with
  | refl => exact r
  | step st _ ih => exact ih (hB.cr2 _ _ r st)

theorem head_exp {B : Ty} (hB : CR B) {n : List Unit} (b : T (() :: n)) (hb : SNt b) :
    ∀ u, SNt u → Red B (inst b u) → Red B (.app (.lam b) u) := by
  induction hb with
  | intro b _ ihb =>
    intro u hu
    induction hu with
    | intro u hacc ihu =>
      intro hr
      refine hB.cr3 _ (ne_app _ _) (fun v st => ?_)
      rcases beta_app_inv st (.lam b) u rfl with ⟨a', ha, e⟩ | ⟨u', hu', e⟩ | ⟨t0, ea, e⟩
      · match beta_lam_inv ha b rfl with
        | ⟨b', hb', e'⟩ =>
          rw [e, e']
          exact ihb b' hb' u (.intro u hacc) (hB.cr2 _ _ hr (beta_sub hb' (single u)))
      · rw [e]
        exact ihu u' hu' (red_star hB (star_sub' b (σ := single u) (τ := single u') (fun v => match v with
          | .z => .one hu'
          | .s _ => .refl _)) hr)
      · have et : b = t0 := congrArg lamBody ea
        rw [e, ← et]
        exact hr

theorem sub_var_ren {m n : List Unit} (r : V m → V n) (t : T m) : sub (fun v => T.var (r v)) t = ren r t := by
  rw [← sub_ren t T.var r, sub_var]

/-- the fundamental lemma: typed terms are reducible under reducible substitutions -/
theorem fund {n : List Unit} {Γ : V n → Ty} {t : T n} {A : Ty} (d : Typed Γ t A) :
    ∀ {m : List Unit} (σ : V n → T m), (∀ x, Red (Γ x) (σ x)) → Red A (sub σ t) := by
  induction d with
  | var x => exact fun σ h => h x
  | @app n Γ f a A B _ _ ih1 ih2 =>
    intro m σ h
    have := ih1 σ h (fun v => v) (sub σ a) (ih2 σ h)
    rw [ren_id] at this
    exact this
  | @lam n Γ b A B _ ih =>
    intro m σ h m' r u hu
    show Red B (T.app (T.lam (ren (lift r) (sub (liftS σ) b))) u)
    -- the substitution after instantiating u
    let τ : V (() :: n) → T m' := fun x => match x with
      | .z => u
      | .s y => ren r (σ y)
    have hτ : ∀ x, Red (consT A Γ x) (τ x) := fun x => match x with
      | .z => hu
      | .s y => (cr _).mono r (σ y) (h y)
    have e1 : inst (ren (lift r) (sub (liftS σ) b)) u = sub τ b := by
      show sub (single u) (ren (lift r) (sub (liftS σ) b)) = _
      rw [sub_ren, sub_sub]
      refine sub_ext b (fun x => ?_)
      match x with
      | .z => rfl
      | .s y =>
        show sub (fun w => single u (lift r w)) (ren V.s (σ y)) = ren r (σ y)
        rw [sub_ren]
        exact sub_var_ren r (σ y)
    -- the body is strongly normalizing
    let σ0 : V (() :: n) → T (() :: m') := fun x => ren (lift r) (liftS σ x)
    have hσ0 : ∀ x, Red (consT A Γ x) (σ0 x) := fun x => match x with
      | .z => var_red (cr A) .z
      | .s y => (cr _).mono (lift r) _ ((cr _).mono V.s (σ y) (h y))
    have e2 : ren (lift r) (sub (liftS σ) b) = sub σ0 b := ren_sub b (lift r) (liftS σ)
    have hsnb : SNt (ren (lift r) (sub (liftS σ) b)) := by
      rw [e2]; exact (cr B).cr1 _ (ih σ0 hσ0)
    exact head_exp (cr B) _ hsnb u ((cr A).cr1 u hu) (by rw [e1]; exact ih τ hτ)

/-- strong normalization of the simply typed λ-calculus -/
theorem strong_normalization {n : List Unit} {Γ : V n → Ty} {t : T n} {A : Ty} (d : Typed Γ t A) : SNt t := by
  have h := fund d T.var (fun x => var_red (cr _) x)
  rw [sub_var] at h
  exact (cr A).cr1 t h

end SN

end Found

#print axioms Found.SN.beta_app_inv
#print axioms Found.SN.ren_reflect
#print axioms Found.SN.sn_ren
#print axioms Found.SN.sn_unren
#print axioms Found.SN.cr
#print axioms Found.SN.head_exp
#print axioms Found.SN.fund
#print axioms Found.SN.strong_normalization
#print axioms Found.SN.beqN_refl
#print axioms Found.SN.tag_ne
#print axioms Found.SN.beta_lam_inv
#print axioms Found.SN.beta_var
#print axioms Found.SN.beta_ren
#print axioms Found.SN.sn_back
#print axioms Found.SN.sn_appL
#print axioms Found.SN.tag_ren
#print axioms Found.SN.ren_id
#print axioms Found.SN.beta_sub
#print axioms Found.SN.star_tr
#print axioms Found.SN.star_ren'
#print axioms Found.SN.star_sub'
#print axioms Found.SN.ne_app
#print axioms Found.SN.ne_var
#print axioms Found.SN.var_red
#print axioms Found.SN.red_star
#print axioms Found.SN.sub_var_ren
