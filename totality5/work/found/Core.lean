/-
  T59. found/Core — the core: the stem (setoids, any universe u, maps
  respecting ≈, equality of maps pointwise) is closed under the seven
  operations, each with its universal property.

    1. products, sums            (prodS from CCC; sumS here)
    2. function spaces           (expS / setdCCC from CCC, universe-polymorphic)
    3. subobjects, power (Ω)     (subU, OmegaU = ULift Prop with ↔; power = X ⇒ Ω)
    4. quotients                 (by any coarser equivalence)
    5. induction, coinduction    (W-types: initial algebras; streams: final coalgebras)
    6. universes                 (the setoid of small setoids, ≈ = isomorphism)
    7. sheaves, localization     (localization at any relation; nuclei: T108)

  The same statements are checked in Cubical Agda: work/agda/Core.agda.
  Lean 4 core only, hand-written proofs, no axioms.
  CIC dependence: Ω = ULift Prop (impredicative Prop) in 3; W-types are Lean inductives.
-/
import found.CCC

namespace Found

namespace Core

universe u

/-! ## 1. Sums (products: prodS, CCC) -/

def sumEqv (X Y : Setd.{u}) : X.car ⊕ Y.car → X.car ⊕ Y.car → Prop
  | .inl a, .inl b => X.eqv a b
  | .inl _, .inr _ => False
  | .inr _, .inl _ => False
  | .inr a, .inr b => Y.eqv a b

def sumS (X Y : Setd.{u}) : Setd.{u} where
  car := X.car ⊕ Y.car
  eqv := sumEqv X Y
  refl p := by cases p with
    | inl a => exact X.refl a
    | inr b => exact Y.refl b
  symm {p q} h := by
    cases p <;> cases q
    · exact X.symm h
    · exact h.elim
    · exact h.elim
    · exact Y.symm h
  trans {p q r} h k := by
    cases p <;> cases q <;> cases r
    · exact X.trans h k
    · exact k.elim
    · exact h.elim
    · exact h.elim
    · exact h.elim
    · exact h.elim
    · exact k.elim
    · exact Y.trans h k

def inl (X Y : Setd.{u}) : SHom X (sumS X Y) := ⟨Sum.inl, fun h => h⟩
def inr (X Y : Setd.{u}) : SHom Y (sumS X Y) := ⟨Sum.inr, fun h => h⟩

def copair {X Y Z : Setd.{u}} (f : SHom X Z) (g : SHom Y Z) : SHom (sumS X Y) Z where
  fn p := match p with
    | .inl a => f.fn a
    | .inr b => g.fn b
  resp {p q} h := by
    cases p <;> cases q
    · exact f.resp h
    · exact h.elim
    · exact h.elim
    · exact g.resp h

theorem copair_inl {X Y Z : Setd.{u}} (f : SHom X Z) (g : SHom Y Z) :
    SetdCat.heq (SetdCat.comp (inl X Y) (copair f g)) f := fun a => Z.refl (f.fn a)

theorem copair_inr {X Y Z : Setd.{u}} (f : SHom X Z) (g : SHom Y Z) :
    SetdCat.heq (SetdCat.comp (inr X Y) (copair f g)) g := fun b => Z.refl (g.fn b)

theorem copair_uniq {X Y Z : Setd.{u}} (f : SHom X Z) (g : SHom Y Z) (h : SHom (sumS X Y) Z)
    (hf : SetdCat.heq (SetdCat.comp (inl X Y) h) f) (hg : SetdCat.heq (SetdCat.comp (inr X Y) h) g) :
    SetdCat.heq h (copair f g)
  | .inl a => hf a
  | .inr b => hg b

/-- products are the CCC's (universe-polymorphic) -/
def prod (X Y : Setd.{u}) : Product SetdCat.{u} X Y := setdProduct X Y

/-! ## 2. Function spaces -/

def ccc : CCC SetdCat.{u} := setdCCC

/-! ## 3. Subobjects and power -/

def OmegaU : Setd.{u} :=
  ⟨ULift.{u} Prop, fun p q => (p.down ↔ q.down), fun _ => Iff.rfl, fun h => h.symm, fun h k => h.trans k⟩

def RespP (X : Setd.{u}) (φ : X.car → Prop) : Prop := ∀ {x y}, X.eqv x y → φ x → φ y

def subU (X : Setd.{u}) (φ : X.car → Prop) : Setd.{u} :=
  ⟨{x // φ x}, fun a b => X.eqv a.val b.val, fun a => X.refl a.val, fun h => X.symm h, fun h k => X.trans h k⟩

def chiU {X : Setd.{u}} (φ : X.car → Prop) (h : RespP X φ) : SHom X OmegaU :=
  ⟨fun x => ⟨φ x⟩, fun e => ⟨h e, h (X.symm e)⟩⟩

/-- classification: membership in the subobject is truth of χ -/
theorem chiU_spec {X : Setd.{u}} (φ : X.car → Prop) (h : RespP X φ) (x : X.car) :
    (∃ s : (subU X φ).car, X.eqv s.val x) ↔ ((chiU φ h).fn x).down :=
  ⟨fun ⟨s, e⟩ => h e s.property, fun p => ⟨⟨x, p⟩, X.refl x⟩⟩

/-- uniqueness of χ: predicates with equivalent characteristic maps agree -/
theorem chiU_uniq {X : Setd.{u}} (φ ψ : X.car → Prop) (hφ : RespP X φ) (hψ : RespP X ψ)
    (e : SetdCat.heq (chiU φ hφ) (chiU ψ hψ)) (x : X.car) : φ x ↔ ψ x := e x

def power (X : Setd.{u}) : Setd.{u} := expS X OmegaU

/-! ## 4. Quotients -/

structure Coarser (X : Setd.{u}) where
  R : X.car → X.car → Prop
  refl : ∀ a, R a a
  symm : ∀ {a b}, R a b → R b a
  trans : ∀ {a b c}, R a b → R b c → R a c
  coarser : ∀ {a b}, X.eqv a b → R a b

def quot {X : Setd.{u}} (C : Coarser X) : Setd.{u} := ⟨X.car, C.R, C.refl, C.symm, C.trans⟩

def proj {X : Setd.{u}} (C : Coarser X) : SHom X (quot C) := ⟨fun x => x, fun h => C.coarser h⟩

def qlift {X Y : Setd.{u}} (C : Coarser X) (f : SHom X Y) (hf : ∀ {a b}, C.R a b → Y.eqv (f.fn a) (f.fn b)) :
    SHom (quot C) Y := ⟨f.fn, hf⟩

theorem qlift_comm {X Y : Setd.{u}} (C : Coarser X) (f : SHom X Y)
    (hf : ∀ {a b}, C.R a b → Y.eqv (f.fn a) (f.fn b)) :
    SetdCat.heq (SetdCat.comp (proj C) (qlift C f hf)) f := fun x => Y.refl (f.fn x)

theorem qlift_uniq {X Y : Setd.{u}} (C : Coarser X) (f : SHom X Y)
    (hf : ∀ {a b}, C.R a b → Y.eqv (f.fn a) (f.fn b)) (g : SHom (quot C) Y)
    (hg : SetdCat.heq (SetdCat.comp (proj C) g) f) : SetdCat.heq g (qlift C f hf) := hg

/-! ## 5a. Induction: W-types are initial algebras -/

inductive W (A : Type u) (B : A → Type u) : Type u where
  | sup (a : A) (f : B a → W A B) : W A B

def WS (A : Type u) (B : A → Type u) : Setd.{u} :=
  ⟨W A B, Eq, fun _ => rfl, fun h => h.symm, fun h k => h.trans k⟩

/-- an algebra for the polynomial functor on a setoid -/
structure Alg (A : Type u) (B : A → Type u) where
  X : Setd.{u}
  alg : (a : A) → (B a → X.car) → X.car

def fold {A : Type u} {B : A → Type u} (M : Alg A B) : W A B → M.X.car
  | .sup a f => M.alg a (fun b => fold M (f b))

theorem fold_eq {A : Type u} {B : A → Type u} (M : Alg A B) (a : A) (f : B a → W A B) :
    fold M (.sup a f) = M.alg a (fun b => fold M (f b)) := rfl

/-- uniqueness of the fold (algebra map), up to ≈, when alg respects pointwise ≈ -/
theorem fold_uniq {A : Type u} {B : A → Type u} (M : Alg A B)
    (hM : ∀ a (g g' : B a → M.X.car), (∀ b, M.X.eqv (g b) (g' b)) → M.X.eqv (M.alg a g) (M.alg a g'))
    (h : W A B → M.X.car) (hh : ∀ a f, M.X.eqv (h (.sup a f)) (M.alg a (fun b => h (f b)))) :
    ∀ w, M.X.eqv (h w) (fold M w)
  | .sup a f => M.X.trans (hh a f) (hM a _ _ (fun b => fold_uniq M hM h hh (f b)))

/-! ## 5b. Coinduction: streams are final coalgebras -/

def StreamS (A : Setd.{u}) : Setd.{u} :=
  ⟨Nat → A.car, fun s t => ∀ n, A.eqv (s n) (t n), fun s n => A.refl (s n),
   fun h n => A.symm (h n), fun h k n => A.trans (h n) (k n)⟩

def unfold {A : Setd.{u}} {S : Type u} (c : S → A.car × S) (x : S) : Nat → A.car
  | 0 => (c x).1
  | n + 1 => unfold c (c x).2 n

theorem unfold_uniq {A : Setd.{u}} {S : Type u} (c : S → A.car × S) (f : S → Nat → A.car)
    (hh : ∀ x, A.eqv (f x 0) (c x).1) (ht : ∀ x n, A.eqv (f x (n + 1)) (f (c x).2 n)) :
    ∀ n x, A.eqv (f x n) (unfold c x n)
  | 0, x => hh x
  | n + 1, x => A.trans (ht x n) (unfold_uniq c f hh ht n (c x).2)

/-! ## 6. Universes: the setoid of small setoids -/

def Iso' (X Y : Setd.{u}) : Prop :=
  ∃ f : SHom X Y, ∃ g : SHom Y X, (∀ x, X.eqv (g.fn (f.fn x)) x) ∧ (∀ y, Y.eqv (f.fn (g.fn y)) y)

theorem iso_refl (X : Setd.{u}) : Iso' X X :=
  ⟨⟨fun x => x, fun h => h⟩, ⟨fun x => x, fun h => h⟩, fun x => X.refl x, fun x => X.refl x⟩

theorem iso_symm {X Y : Setd.{u}} (h : Iso' X Y) : Iso' Y X :=
  match h with
  | ⟨f, g, a, b⟩ => ⟨g, f, b, a⟩

theorem iso_trans {X Y Z : Setd.{u}} (h : Iso' X Y) (k : Iso' Y Z) : Iso' X Z :=
  match h, k with
  | ⟨f, g, a, b⟩, ⟨f', g', a', b'⟩ =>
    ⟨SetdCat.comp f f', SetdCat.comp g' g,
     fun x => X.trans (g.resp (a' (f.fn x))) (a x),
     fun z => Z.trans (f'.resp (b (g'.fn z))) (b' z)⟩

def USetd : Setd.{u + 1} := ⟨Setd.{u}, Iso', iso_refl, iso_symm, iso_trans⟩

/-- the universe is closed under products, up to its own equality -/
theorem prod_resp {X X' Y Y' : Setd.{u}} (h : Iso' X X') (k : Iso' Y Y') :
    Iso' (prodS X Y) (prodS X' Y') :=
  match h, k with
  | ⟨f, g, a, b⟩, ⟨f', g', a', b'⟩ =>
    ⟨⟨fun p => (f.fn p.1, f'.fn p.2), fun e => ⟨f.resp e.1, f'.resp e.2⟩⟩,
     ⟨fun p => (g.fn p.1, g'.fn p.2), fun e => ⟨g.resp e.1, g'.resp e.2⟩⟩,
     fun p => ⟨a p.1, a' p.2⟩, fun p => ⟨b p.1, b' p.2⟩⟩

/-! ## 7. Localization at a relation -/

inductive Gen (X : Setd.{u}) (R : X.car → X.car → Prop) : X.car → X.car → Prop where
  | base {a b} : X.eqv a b → Gen X R a b
  | rel {a b} : R a b → Gen X R a b
  | symm {a b} : Gen X R a b → Gen X R b a
  | trans {a b c} : Gen X R a b → Gen X R b c → Gen X R a c

def loc (X : Setd.{u}) (R : X.car → X.car → Prop) : Setd.{u} :=
  ⟨X.car, Gen X R, fun a => .base (X.refl a), fun h => .symm h, fun h k => .trans h k⟩

def locMap (X : Setd.{u}) (R : X.car → X.car → Prop) : SHom X (loc X R) := ⟨fun x => x, fun h => .base h⟩

theorem gen_resp {X Y : Setd.{u}} (R : X.car → X.car → Prop) (f : SHom X Y)
    (hf : ∀ {a b}, R a b → Y.eqv (f.fn a) (f.fn b)) {a b : X.car} (h : Gen X R a b) :
    Y.eqv (f.fn a) (f.fn b) := by
  induction h with
  | base e => exact f.resp e
  | rel r => exact hf r
  | symm _ ih => exact Y.symm ih
  | trans _ _ ih₁ ih₂ => exact Y.trans ih₁ ih₂

/-- a map inverting R (sending R-related points to ≈-related ones) factors through the localization -/
def locLift {X Y : Setd.{u}} (R : X.car → X.car → Prop) (f : SHom X Y)
    (hf : ∀ {a b}, R a b → Y.eqv (f.fn a) (f.fn b)) : SHom (loc X R) Y :=
  ⟨f.fn, fun h => gen_resp R f hf h⟩

theorem locLift_comm {X Y : Setd.{u}} (R : X.car → X.car → Prop) (f : SHom X Y)
    (hf : ∀ {a b}, R a b → Y.eqv (f.fn a) (f.fn b)) :
    SetdCat.heq (SetdCat.comp (locMap X R) (locLift R f hf)) f := fun x => Y.refl (f.fn x)

theorem locLift_uniq {X Y : Setd.{u}} (R : X.car → X.car → Prop) (f : SHom X Y)
    (hf : ∀ {a b}, R a b → Y.eqv (f.fn a) (f.fn b)) (g : SHom (loc X R) Y)
    (hg : SetdCat.heq (SetdCat.comp (locMap X R) g) f) : SetdCat.heq g (locLift R f hf) := hg

/-- the localization makes R invertible (R-related points become equal) -/
theorem loc_inverts {X : Setd.{u}} (R : X.car → X.car → Prop) {a b : X.car} (r : R a b) :
    (loc X R).eqv ((locMap X R).fn a) ((locMap X R).fn b) := .rel r

end Core

end Found

#print axioms Found.Core.sumS
#print axioms Found.Core.copair_inl
#print axioms Found.Core.copair_inr
#print axioms Found.Core.copair_uniq
#print axioms Found.Core.prod
#print axioms Found.Core.ccc
#print axioms Found.Core.chiU_spec
#print axioms Found.Core.chiU_uniq
#print axioms Found.Core.power
#print axioms Found.Core.qlift_comm
#print axioms Found.Core.qlift_uniq
#print axioms Found.Core.fold_eq
#print axioms Found.Core.fold_uniq
#print axioms Found.Core.unfold_uniq
#print axioms Found.Core.iso_trans
#print axioms Found.Core.USetd
#print axioms Found.Core.prod_resp
#print axioms Found.Core.locLift
#print axioms Found.Core.locLift_comm
#print axioms Found.Core.locLift_uniq
#print axioms Found.Core.loc_inverts
#print axioms Found.Core.iso_refl
#print axioms Found.Core.iso_symm
#print axioms Found.Core.gen_resp
