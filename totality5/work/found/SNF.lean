/-
  T79 line, System F. found/SNF — strong normalization of System F (Curry
  style, on the untyped scoped terms of found/Lambda) by Girard's
  reducibility candidates.
  Part A: candidates (predicates on terms of every scope satisfying CR1–CR3
  and closed under renaming); the strongly normalizing terms form one;
  candidates are closed under the arrow construction and under arbitrary
  intersections (impredicatively).

  Lean 4 core only, hand-written proofs, no axioms.
  CIC dependence: impredicative Prop (∀ over candidates).
-/
import found.SN

namespace Found

namespace SNF

open UL SN

structure Cand where
  P : {n : List Unit} → T n → Prop
  cr1 : ∀ {n} (t : T n), P t → SNt t
  cr2 : ∀ {n} (t t' : T n), P t → Beta t t' → P t'
  cr3 : ∀ {n} (t : T n), Ne t → (∀ t', Beta t t' → P t') → P t
  mono : ∀ {n m} (r : V n → V m) (t : T n), P t → P (ren r t)

def snC : Cand where
  P t := SNt t
  cr1 _ h := h
  cr2 _ t' h st := match h with | .intro _ k => k t' st
  cr3 _ _ h := .intro _ h
  mono r _ h := sn_ren h r

theorem var_in (C : Cand) {n : List Unit} (x : V n) : C.P (.var x) :=
  C.cr3 _ (ne_var x) (fun _ st => (beta_var st x rfl).elim)

def arrC (A B : Cand) : Cand where
  P t := ∀ {m : List Unit} (r : _ → V m) (u : T m), A.P u → B.P (.app (ren r t) u)
  cr1 t h := sn_unren V.s (sn_appL (B.cr1 _ (h V.s (.var .z) (var_in A .z))))
  cr2 t t' h st := fun r u hu => B.cr2 _ _ (h r u hu) (.appL _ (beta_ren st r))
  cr3 t hne h := fun r u hu => by
    have hsn := A.cr1 u hu
    induction hsn with
    | intro u _ ih =>
      refine B.cr3 _ (ne_app _ _) (fun v st => ?_)
      rcases beta_app_inv st (ren r t) u rfl with ⟨a', ha, e⟩ | ⟨b', hb, e⟩ | ⟨t0, ea, _⟩
      · match ren_reflect t r a' ha with
        | ⟨t1, h1, e1⟩ => rw [e, e1]; exact h t1 h1 r u hu
      · rw [e]; exact ih b' hb (A.cr2 _ _ hu hb)
      · exact (hne (by rw [← tag_ren r t, ea]; rfl)).elim
  mono r t h := fun r' u hu => by
    rw [ren_ren]
    exact h (fun v => r' (r v)) u hu

/-- intersection of all candidates F C -/
def allC (F : Cand → Cand) : Cand where
  P t := ∀ C : Cand, (F C).P t
  cr1 t h := (F snC).cr1 t (h snC)
  cr2 t t' h st := fun C => (F C).cr2 t t' (h C) st
  cr3 t hne h := fun C => (F C).cr3 t hne (fun t' st => h t' st C)
  mono r t h := fun C => (F C).mono r t (h C)

/-! ## Part B: types, interpretation, substitution lemma -/

inductive Ty where
  | var : Nat → Ty
  | arr : Ty → Ty → Ty
  | all : Ty → Ty

def upN (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => f i + 1

def tren (f : Nat → Nat) : Ty → Ty
  | .var i => .var (f i)
  | .arr A B => .arr (tren f A) (tren f B)
  | .all A => .all (tren (upN f) A)

def upT (σ : Nat → Ty) : Nat → Ty
  | 0 => .var 0
  | i + 1 => tren Nat.succ (σ i)

def tsub (σ : Nat → Ty) : Ty → Ty
  | .var i => σ i
  | .arr A B => .arr (tsub σ A) (tsub σ B)
  | .all A => .all (tsub (upT σ) A)

def consC (C : Cand) (ρ : Nat → Cand) : Nat → Cand
  | 0 => C
  | i + 1 => ρ i

def interp : Ty → (Nat → Cand) → Cand
  | .var i, ρ => ρ i
  | .arr A B, ρ => arrC (interp A ρ) (interp B ρ)
  | .all A, ρ => allC (fun C => interp A (consC C ρ))

def CEq (C D : Cand) : Prop := ∀ {n : List Unit} (t : T n), C.P t ↔ D.P t

theorem interp_ext : (A : Ty) → {ρ ρ' : Nat → Cand} → (∀ i, CEq (ρ i) (ρ' i)) → CEq (interp A ρ) (interp A ρ')
  | .var i, _, _, h => h i
  | .arr A B, _, _, h => fun _ =>
    ⟨fun k {_} r u hu => (interp_ext B h _).mp (k r u ((interp_ext A h u).mpr hu)),
     fun k {_} r u hu => (interp_ext B h _).mpr (k r u ((interp_ext A h u).mp hu))⟩
  | .all A, ρ, ρ', h => fun t =>
    have hc : ∀ C, ∀ i, CEq (consC C ρ i) (consC C ρ' i) := fun _ i => match i with
      | 0 => fun _ => Iff.rfl
      | i + 1 => h i
    ⟨fun k C => (interp_ext A (hc C) t).mp (k C), fun k C => (interp_ext A (hc C) t).mpr (k C)⟩

theorem interp_ren : (A : Ty) → (f : Nat → Nat) → (ρ : Nat → Cand) →
    CEq (interp (tren f A) ρ) (interp A (fun i => ρ (f i)))
  | .var _, _, _ => fun _ => Iff.rfl
  | .arr A B, f, ρ => fun _ =>
    ⟨fun k {_} r u hu => (interp_ren B f ρ _).mp (k r u ((interp_ren A f ρ u).mpr hu)),
     fun k {_} r u hu => (interp_ren B f ρ _).mpr (k r u ((interp_ren A f ρ u).mp hu))⟩
  | .all A, f, ρ => fun t =>
    have hc : ∀ C, CEq (interp (tren (upN f) A) (consC C ρ)) (interp A (consC C (fun i => ρ (f i)))) := fun C =>
      fun t => (interp_ren A (upN f) (consC C ρ) t).trans
        (interp_ext A (ρ := fun i => consC C ρ (upN f i)) (ρ' := consC C (fun i => ρ (f i)))
          (fun i => match i with | 0 => fun _ => Iff.rfl | _ + 1 => fun _ => Iff.rfl) t)
    ⟨fun k C => (hc C t).mp (k C), fun k C => (hc C t).mpr (k C)⟩

theorem interp_sub : (A : Ty) → (σ : Nat → Ty) → (ρ : Nat → Cand) →
    CEq (interp (tsub σ A) ρ) (interp A (fun i => interp (σ i) ρ))
  | .var _, _, _ => fun _ => Iff.rfl
  | .arr A B, σ, ρ => fun _ =>
    ⟨fun k {_} r u hu => (interp_sub B σ ρ _).mp (k r u ((interp_sub A σ ρ u).mpr hu)),
     fun k {_} r u hu => (interp_sub B σ ρ _).mpr (k r u ((interp_sub A σ ρ u).mp hu))⟩
  | .all A, σ, ρ => fun t =>
    have hc : ∀ C, CEq (interp (tsub (upT σ) A) (consC C ρ)) (interp A (consC C (fun i => interp (σ i) ρ))) :=
      fun C {_} t => (interp_sub A (upT σ) (consC C ρ) t).trans (interp_ext A
        (ρ := fun i => interp (upT σ i) (consC C ρ)) (ρ' := consC C (fun i => interp (σ i) ρ)) (fun i => match i with
        | 0 => fun _ => Iff.rfl
        | i + 1 => fun t' => interp_ren (σ i) Nat.succ (consC C ρ) t') t)
    ⟨fun k C => (hc C t).mp (k C), fun k C => (hc C t).mpr (k C)⟩

def single0 (B : Ty) : Nat → Ty
  | 0 => B
  | i + 1 => .var i

theorem interp_inst (A B : Ty) (ρ : Nat → Cand) : CEq (interp (tsub (single0 B) A) ρ) (interp A (consC (interp B ρ) ρ)) :=
  fun t => (interp_sub A (single0 B) ρ t).trans
    (interp_ext A (ρ := fun i => interp (single0 B i) ρ) (ρ' := consC (interp B ρ) ρ)
      (fun i => match i with | 0 => fun _ => Iff.rfl | _ + 1 => fun _ => Iff.rfl) t)

/-! ## Part C: typing, the fundamental lemma, strong normalization -/

def consTy {n : List Unit} (A : Ty) (Γ : V n → Ty) : V (() :: n) → Ty
  | .z => A
  | .s x => Γ x

/-- Curry-style System F -/
inductive TypedF : {n : List Unit} → (V n → Ty) → T n → Ty → Prop where
  | var {n} {Γ : V n → Ty} (x : V n) : TypedF Γ (.var x) (Γ x)
  | app {n} {Γ : V n → Ty} {f a : T n} {A B : Ty} : TypedF Γ f (.arr A B) → TypedF Γ a A → TypedF Γ (.app f a) B
  | lam {n} {Γ : V n → Ty} {b : T (() :: n)} {A B : Ty} : TypedF (consTy A Γ) b B → TypedF Γ (.lam b) (.arr A B)
  | tabs {n} {Γ : V n → Ty} {t : T n} {A : Ty} : TypedF (fun x => tren Nat.succ (Γ x)) t A → TypedF Γ t (.all A)
  | tapp {n} {Γ : V n → Ty} {t : T n} {A : Ty} (B : Ty) : TypedF Γ t (.all A) → TypedF Γ t (tsub (single0 B) A)

theorem cand_star (B : Cand) {n : List Unit} {t t' : T n} (h : Star Beta t t') (r : B.P t) : B.P t' := by
  induction h with
  | refl => exact r
  | step st _ ih => exact ih (B.cr2 _ _ r st)

theorem head_expC (B : Cand) {n : List Unit} (b : T (() :: n)) (hb : SNt b) :
    ∀ u, SNt u → B.P (inst b u) → B.P (.app (.lam b) u) := by
  induction hb with
  | intro b _ ihb =>
    intro u hu
    induction hu with
    | intro u hacc ihu =>
      intro hr
      refine B.cr3 _ (ne_app _ _) (fun v st => ?_)
      rcases beta_app_inv st (.lam b) u rfl with ⟨a', ha, e⟩ | ⟨u', hu', e⟩ | ⟨t0, ea, e⟩
      · match beta_lam_inv ha b rfl with
        | ⟨b', hb', e'⟩ =>
          rw [e, e']
          exact ihb b' hb' u (.intro u hacc) (B.cr2 _ _ hr (beta_sub hb' (single u)))
      · rw [e]
        exact ihu u' hu' (cand_star B (star_sub' b (σ := single u) (τ := single u') (fun v => match v with
          | .z => .one hu'
          | .s _ => .refl _)) hr)
      · have et : b = t0 := congrArg lamBody ea
        rw [e, ← et]
        exact hr

theorem fundF {n : List Unit} {Γ : V n → Ty} {t : T n} {A : Ty} (d : TypedF Γ t A) :
    ∀ (ρ : Nat → Cand) {m : List Unit} (σ : V n → T m), (∀ x, (interp (Γ x) ρ).P (σ x)) → (interp A ρ).P (sub σ t) := by
  induction d with
  | var x => exact fun _ {_} _ h => h x
  | @app n Γ f a A B _ _ ih1 ih2 =>
    intro ρ m σ h
    have := ih1 ρ σ h (fun v => v) (sub σ a) (ih2 ρ σ h)
    rw [ren_id] at this
    exact this
  | @lam n Γ b A B _ ih =>
    intro ρ m σ h m' r u hu
    show (interp B ρ).P (T.app (T.lam (ren (lift r) (sub (liftS σ) b))) u)
    let τ : V (() :: n) → T m' := fun x => match x with
      | .z => u
      | .s y => ren r (σ y)
    have hτ : ∀ x, (interp (consTy A Γ x) ρ).P (τ x) := fun x => match x with
      | .z => hu
      | .s y => (interp _ ρ).mono r (σ y) (h y)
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
    let σ0 : V (() :: n) → T (() :: m') := fun x => ren (lift r) (liftS σ x)
    have hσ0 : ∀ x, (interp (consTy A Γ x) ρ).P (σ0 x) := fun x => match x with
      | .z => var_in (interp A ρ) .z
      | .s y => (interp _ ρ).mono (lift r) _ ((interp _ ρ).mono V.s (σ y) (h y))
    have e2 : ren (lift r) (sub (liftS σ) b) = sub σ0 b := ren_sub b (lift r) (liftS σ)
    have hsnb : SNt (ren (lift r) (sub (liftS σ) b)) := by
      rw [e2]; exact (interp B ρ).cr1 _ (ih ρ σ0 hσ0)
    exact head_expC (interp B ρ) _ hsnb u ((interp A ρ).cr1 u hu) (by rw [e1]; exact ih ρ τ hτ)
  | @tabs n Γ t A _ ih =>
    intro ρ m σ h C
    exact ih (consC C ρ) σ (fun x => (interp_ren (Γ x) Nat.succ (consC C ρ) (σ x)).mpr (h x))
  | @tapp n Γ t A B _ ih =>
    intro ρ m σ h
    exact (interp_inst A B ρ _).mpr (ih ρ σ h (interp B ρ))

/-- strong normalization of System F -/
theorem strong_normalization_F {n : List Unit} {Γ : V n → Ty} {t : T n} {A : Ty} (d : TypedF Γ t A) : SNt t := by
  have h := fundF d (fun _ => snC) T.var (fun x => var_in _ x)
  rw [sub_var] at h
  exact (interp A _).cr1 t h

end SNF

end Found

#print axioms Found.SNF.arrC
#print axioms Found.SNF.allC
#print axioms Found.SNF.interp_sub
#print axioms Found.SNF.interp_inst
#print axioms Found.SNF.fundF
#print axioms Found.SNF.strong_normalization_F
#print axioms Found.SNF.var_in
#print axioms Found.SNF.interp_ext
#print axioms Found.SNF.interp_ren
#print axioms Found.SNF.cand_star
#print axioms Found.SNF.head_expC
