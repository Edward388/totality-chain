/-
  T116 line. found/GraphModel — a model of the untyped λ-calculus
  (found/Lambda): Engeler's graph model.  D = sets of Engeler elements
  (atoms and pairs (finite list, element)); application
  F·X = {b | ∃ finite l ⊆ X, (l, b) ∈ F}; abstraction of f = its graph on
  finite sets.  Every term denotes a monotone, finitely determined function
  of its environment; β holds for such functions; hence β-steps preserve
  denotations (soundness).  Equalities are pointwise ↔ (no funext, no
  propext).  The extensional model D ≅ D^D (Scott's D∞) is the remaining part.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Lambda

namespace Found

namespace GM

open UL

inductive Eg where
  | atom : Nat → Eg
  | arr : List Eg → Eg → Eg

abbrev D := Eg → Prop

def Fin (l : List Eg) (X : D) : Prop := ∀ e, e ∈ l → X e
def setL (l : List Eg) : D := fun e => e ∈ l

def app (F X : D) : D := fun b => ∃ l, Fin l X ∧ F (.arr l b)

def lam (f : D → D) : D
  | .atom _ => False
  | .arr l b => f (setL l) b

def Eqv (X Y : D) : Prop := ∀ e, X e ↔ Y e
def Sub (X Y : D) : Prop := ∀ e, X e → Y e

def consD {n : List Unit} (X : D) (ρ : V n → D) : V (() :: n) → D
  | .z => X
  | .s x => ρ x

def den : {n : List Unit} → T n → (V n → D) → D
  | _, .var x, ρ => ρ x
  | _, .app a b, ρ => app (den a ρ) (den b ρ)
  | _, .lam t, ρ => lam (fun X => den t (consD X ρ))

/-! monotonicity -/

theorem den_mono : {n : List Unit} → (t : T n) → {ρ ρ' : V n → D} → (∀ x, Sub (ρ x) (ρ' x)) → Sub (den t ρ) (den t ρ')
  | _, .var x, _, _, h => h x
  | _, .app a b, _, _, h => fun _ ⟨l, hl, ha⟩ => ⟨l, fun e' m => den_mono b h e' (hl e' m), den_mono a h _ ha⟩
  | _, .lam t, ρ, ρ', h => fun e he => match e, he with
    | .arr l b, hb => den_mono t (ρ := consD (setL l) ρ) (ρ' := consD (setL l) ρ')
        (fun x => match x with | .z => fun _ h => h | .s y => h y) b hb

theorem den_ext {n : List Unit} (t : T n) {ρ ρ' : V n → D} (h : ∀ x, Eqv (ρ x) (ρ' x)) : Eqv (den t ρ) (den t ρ') :=
  fun e => ⟨den_mono t (fun x e' => (h x e').mp) e, den_mono t (fun x e' => (h x e').mpr) e⟩

/-! finite determination -/

def FEnv (n : List Unit) := V n → List Eg

def fenv {n : List Unit} (F : FEnv n) : V n → D := fun x => setL (F x)

def FLe {n : List Unit} (F : FEnv n) (ρ : V n → D) : Prop := ∀ x, Fin (F x) (ρ x)

def fempty (n : List Unit) : FEnv n := fun _ => []

def funion {n : List Unit} (F G : FEnv n) : FEnv n := fun x => F x ++ G x

theorem mem_app_l {a : Eg} : (l k : List Eg) → a ∈ l → a ∈ l ++ k
  | _ :: _, _, .head _ => .head _
  | _ :: l, k, .tail _ m => .tail _ (mem_app_l l k m)

theorem mem_app_r {a : Eg} : (l k : List Eg) → a ∈ k → a ∈ l ++ k
  | [], _, m => m
  | _ :: l, k, m => .tail _ (mem_app_r l k m)

theorem mem_app_inv {a : Eg} : (l k : List Eg) → a ∈ l ++ k → a ∈ l ∨ a ∈ k
  | [], _, m => Or.inr m
  | _ :: l, k, m => by
    cases m with
    | head => exact Or.inl (.head _)
    | tail _ m' => exact (mem_app_inv l k m').elim (fun h => Or.inl (.tail _ h)) Or.inr

theorem funion_le {n : List Unit} {F G : FEnv n} {ρ : V n → D} (h1 : FLe F ρ) (h2 : FLe G ρ) : FLe (funion F G) ρ :=
  fun x e m => (mem_app_inv _ _ m).elim (h1 x e) (h2 x e)

theorem sub_union_l {n : List Unit} (F G : FEnv n) : ∀ x, Sub (fenv F x) (fenv (funion F G) x) :=
  fun _ _ m => mem_app_l _ _ m

theorem sub_union_r {n : List Unit} (F G : FEnv n) : ∀ x, Sub (fenv G x) (fenv (funion F G) x) :=
  fun _ _ m => mem_app_r _ _ m

def decV : {n : List Unit} → V n → V n → Bool
  | _, .z, .z => true
  | _, .z, .s _ => false
  | _, .s _, .z => false
  | _, .s x, .s y => decV x y

theorem decV_refl : {n : List Unit} → (x : V n) → decV x x = true
  | _, .z => rfl
  | _, .s x => decV_refl x

theorem decV_eq : {n : List Unit} → (x y : V n) → decV x y = true → x = y
  | _, .z, .z, _ => rfl
  | _, .z, .s _, h => Bool.noConfusion h
  | _, .s _, .z, h => Bool.noConfusion h
  | _, .s x, .s y, h => congrArg V.s (decV_eq x y h)

def single1 {n : List Unit} (y : V n) (b : Eg) : FEnv n := fun x =>
  match decV x y with
  | true => [b]
  | false => []

theorem single1_le {n : List Unit} (y : V n) (b : Eg) (ρ : V n → D) (hb : ρ y b) : FLe (single1 y b) ρ := by
  intro x e m
  unfold single1 at m
  cases h : decV x y with
  | true =>
    rw [h] at m
    have := decV_eq x y h
    subst this
    cases m with
    | head => exact hb
    | tail _ m' => exact nomatch m'
  | false => rw [h] at m; exact nomatch m

theorem single1_mem {n : List Unit} (y : V n) (b : Eg) : fenv (single1 y b) y b := by
  show b ∈ single1 y b y
  unfold single1
  rw [decV_refl]
  exact .head _

/-- every denotation is finitely determined -/
theorem fd : {n : List Unit} → (t : T n) → (ρ : V n → D) → (b : Eg) → den t ρ b →
    ∃ F : FEnv n, FLe F ρ ∧ den t (fenv F) b
  | _, .var y, ρ, b, h => ⟨single1 y b, single1_le y b ρ h, single1_mem y b⟩
  | _, .app a c, ρ, b, h => by
    obtain ⟨l, hl, ha⟩ := (h : ∃ l, Fin l (den c ρ) ∧ den a ρ (.arr l b))
    match fd a ρ _ ha with
    | ⟨F1, h1, d1⟩ =>
      have hall : ∀ k : List Eg, (∀ e, e ∈ k → den c ρ e) → ∃ G : FEnv _, FLe G ρ ∧ ∀ e, e ∈ k → den c (fenv G) e := by
        intro k
        induction k with
        | nil => exact fun _ => ⟨fempty _, ⟨(fun _ _ (m : _ ∈ ([] : List Eg)) => nomatch m), (fun _ (m : _ ∈ ([] : List Eg)) => nomatch m)⟩⟩
        | cons e k ih => exact fun hk => match fd c ρ e (hk e (.head _)), ih (fun e' m => hk e' (.tail _ m)) with
          | ⟨Fe, he, de⟩, ⟨G, hG, dG⟩ => ⟨funion Fe G, funion_le he hG, fun e' m => by
              cases m with
              | head => exact den_mono c (sub_union_l Fe G) _ de
              | tail _ m' => exact den_mono c (sub_union_r Fe G) _ (dG e' m')⟩
      match hall l hl with
      | ⟨G, hG, dG⟩ => exact ⟨funion F1 G, funion_le h1 hG,
          ⟨l, fun e m => den_mono c (sub_union_r F1 G) _ (dG e m), den_mono a (sub_union_l F1 G) _ d1⟩⟩
  | _, .lam t, ρ, .arr l b, h => by
    match fd t (consD (setL l) ρ) b h with
    | ⟨F'', h'', d''⟩ =>
      refine ⟨fun x => F'' (.s x), fun x => h'' (.s x), ?_⟩
      show den t (consD (setL l) (fenv fun x => F'' (.s x))) b
      exact den_mono t (ρ := fenv F'') (ρ' := consD (setL l) (fenv fun x => F'' (.s x))) (fun x => match x with
        | .z => fun e m => h'' .z e m
        | .s _ => fun _ m => m) b d''
  | _, .lam _, _, .atom _, h => h.elim

/-- continuity in the first variable -/
theorem cont {n : List Unit} (t : T (() :: n)) (ρ : V n → D) (X : D) (b : Eg) (h : den t (consD X ρ) b) :
    ∃ l, Fin l X ∧ den t (consD (setL l) ρ) b :=
  match fd t (consD X ρ) b h with
  | ⟨F, hF, dF⟩ => ⟨F .z, hF .z, den_mono t (ρ := fenv F) (ρ' := consD (setL (F .z)) ρ) (fun x => match x with
      | .z => fun _ m => m
      | .s y => fun e m => hF (.s y) e m) b dF⟩

/-- β for denotations -/
theorem beta_den {n : List Unit} (t : T (() :: n)) (ρ : V n → D) (X : D) :
    Eqv (app (lam (fun Y => den t (consD Y ρ))) X) (den t (consD X ρ)) := fun b =>
  ⟨fun ⟨l, hl, hb⟩ => den_mono t (ρ := consD (setL l) ρ) (ρ' := consD X ρ) (fun x => match x with
      | .z => fun e m => hl e m
      | .s _ => fun _ m => m) b hb,
   fun h => match cont t ρ X b h with
    | ⟨l, hl, hb⟩ => ⟨l, hl, hb⟩⟩

theorem den_ren : {m : List Unit} → (t : T m) → {n : List Unit} → (r : V m → V n) → (ρ : V n → D) →
    Eqv (den (ren r t) ρ) (den t (fun x => ρ (r x)))
  | _, .var _, _, _, _ => fun _ => Iff.rfl
  | _, .app a c, _, r, ρ => fun _ =>
    ⟨fun ⟨l, hl, ha⟩ => ⟨l, fun e m => (den_ren c r ρ e).mp (hl e m), (den_ren a r ρ _).mp ha⟩,
     fun ⟨l, hl, ha⟩ => ⟨l, fun e m => (den_ren c r ρ e).mpr (hl e m), (den_ren a r ρ _).mpr ha⟩⟩
  | _, .lam t, _, r, ρ => fun e => match e with
    | .atom _ => Iff.rfl
    | .arr l b => (den_ren t (lift r) (consD (setL l) ρ) b).trans
        (den_ext t (ρ := fun x => consD (setL l) ρ (lift r x)) (ρ' := consD (setL l) fun x => ρ (r x))
          (fun x => match x with | .z => fun _ => Iff.rfl | .s _ => fun _ => Iff.rfl) b)

theorem den_sub : {m : List Unit} → (t : T m) → {n : List Unit} → (σ : V m → T n) → (ρ : V n → D) →
    Eqv (den (sub σ t) ρ) (den t (fun x => den (σ x) ρ))
  | _, .var _, _, _, _ => fun _ => Iff.rfl
  | _, .app a c, _, σ, ρ => fun _ =>
    ⟨fun ⟨l, hl, ha⟩ => ⟨l, fun e m => (den_sub c σ ρ e).mp (hl e m), (den_sub a σ ρ _).mp ha⟩,
     fun ⟨l, hl, ha⟩ => ⟨l, fun e m => (den_sub c σ ρ e).mpr (hl e m), (den_sub a σ ρ _).mpr ha⟩⟩
  | _, .lam t, _, σ, ρ => fun e => match e with
    | .atom _ => Iff.rfl
    | .arr l b => (den_sub t (liftS σ) (consD (setL l) ρ) b).trans
        (den_ext t (ρ := fun x => den (liftS σ x) (consD (setL l) ρ)) (ρ' := consD (setL l) fun x => den (σ x) ρ)
          (fun x => match x with
            | .z => fun _ => Iff.rfl
            | .s y => fun e' => den_ren (σ y) V.s (consD (setL l) ρ) e') b)

/-- soundness: β-steps preserve denotations -/
theorem sound {n : List Unit} {t t' : T n} (h : Beta t t') : ∀ ρ, Eqv (den t ρ) (den t' ρ) := by
  induction h with
  | beta t u =>
    intro ρ e
    refine (beta_den t ρ (den u ρ) e).trans ?_
    refine (den_ext t (ρ := consD (den u ρ) ρ) (ρ' := fun x => den (UL.single u x) ρ)
      (fun x => match x with | .z => fun _ => Iff.rfl | .s _ => fun _ => Iff.rfl) e).trans ?_
    exact (den_sub t (UL.single u) ρ e).symm
  | appL b _ ih => exact fun ρ e =>
      ⟨fun ⟨l, hl, ha⟩ => ⟨l, hl, (ih ρ _).mp ha⟩, fun ⟨l, hl, ha⟩ => ⟨l, hl, (ih ρ _).mpr ha⟩⟩
  | appR a _ ih => exact fun ρ e =>
      ⟨fun ⟨l, hl, ha⟩ => ⟨l, fun e' m => (ih ρ e').mp (hl e' m), ha⟩,
       fun ⟨l, hl, ha⟩ => ⟨l, fun e' m => (ih ρ e').mpr (hl e' m), ha⟩⟩
  | lam _ ih => exact fun ρ e => match e with
      | .atom _ => Iff.rfl
      | .arr l b => ih (consD (setL l) ρ) b

end GM

end Found

#print axioms Found.GM.fd
#print axioms Found.GM.beta_den
#print axioms Found.GM.den_sub
#print axioms Found.GM.sound
#print axioms Found.GM.den_mono
#print axioms Found.GM.den_ext
#print axioms Found.GM.mem_app_l
#print axioms Found.GM.mem_app_r
#print axioms Found.GM.mem_app_inv
#print axioms Found.GM.funion_le
#print axioms Found.GM.sub_union_l
#print axioms Found.GM.sub_union_r
#print axioms Found.GM.decV_refl
#print axioms Found.GM.decV_eq
#print axioms Found.GM.single1_le
#print axioms Found.GM.single1_mem
#print axioms Found.GM.cont
#print axioms Found.GM.den_ren
