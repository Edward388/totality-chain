/-
  T88, line IZF -> CZF. found/CZF — Aczel's interpretation of constructive
  Zermelo–Fraenkel set theory CZF in type theory, predicatively: the tree
  universe V (W-type over a universe) with equality and membership valued
  in types (Σ, Π, ×, ⊕), never in the impredicative Prop.
  Verified in V:
  * equality is an equivalence, membership respects it;
  * extensionality, ∈-induction (for type-valued properties);
  * empty set, pairing, union, infinity (ω with ∅ and successor);
  * separation for type-valued (small) properties;
  * strong collection;
  * subset collection (the image sets of all functions a → b form the
    collecting set), the CZF replacement of the power set axiom.
  Choice in the metatheory is the projection of Σ (type-theoretic choice).

  Lean 4 core only, hand-written proofs, no axioms.
-/

universe u

namespace Found

namespace CZF

inductive V : Type (u + 1) where
  | sup (A : Type u) (f : A → V) : V

def V.I : V.{u} → Type u
  | .sup A _ => A

def V.f : (x : V.{u}) → x.I → V.{u}
  | .sup _ f => f

/-- type-valued bisimilarity -/
def EqT : V.{u} → V.{u} → Type u
  | .sup A f, .sup B g => (∀ a : A, (b : B) × EqT (f a) (g b)) × (∀ b : B, (a : A) × EqT (f a) (g b))

def MemT (x : V.{u}) : V.{u} → Type u
  | .sup A f => (a : A) × EqT x (f a)

def eq_refl : (x : V.{u}) → EqT x x
  | .sup _ f => (fun a => ⟨a, eq_refl (f a)⟩, fun a => ⟨a, eq_refl (f a)⟩)

def eq_symm : (x y : V.{u}) → EqT x y → EqT y x
  | .sup _ f, .sup _ g, e =>
    (fun b => ⟨(e.2 b).1, eq_symm (f (e.2 b).1) (g b) (e.2 b).2⟩,
     fun a => ⟨(e.1 a).1, eq_symm (f a) (g (e.1 a).1) (e.1 a).2⟩)

def eq_trans : (x y z : V.{u}) → EqT x y → EqT y z → EqT x z
  | .sup _ f, .sup _ g, .sup _ h, p, q =>
    (fun a => ⟨(q.1 (p.1 a).1).1, eq_trans (f a) (g (p.1 a).1) (h (q.1 (p.1 a).1).1) (p.1 a).2 (q.1 (p.1 a).1).2⟩,
     fun c => ⟨(p.2 (q.2 c).1).1, eq_trans (f (p.2 (q.2 c).1).1) (g (q.2 c).1) (h c) (p.2 (q.2 c).1).2 (q.2 c).2⟩)

def mem_resp_l {x x' : V.{u}} (e : EqT x x') : (y : V.{u}) → MemT x y → MemT x' y
  | .sup _ f, m => ⟨m.1, eq_trans x' x (f m.1) (eq_symm x x' e) m.2⟩

def mem_resp_r (x : V.{u}) : (y y' : V.{u}) → EqT y y' → MemT x y → MemT x y'
  | .sup _ f, .sup _ g, e, m => ⟨(e.1 m.1).1, eq_trans x (f m.1) (g (e.1 m.1).1) m.2 (e.1 m.1).2⟩

/-- the elements of a set are its members -/
def mem_f : (y : V.{u}) → (i : y.I) → MemT (y.f i) y
  | .sup _ f, i => ⟨i, eq_refl (f i)⟩

/-! ## extensionality and ∈-induction -/

def ext : (x y : V.{u}) → (∀ z, MemT z x → MemT z y) → (∀ z, MemT z y → MemT z x) → EqT x y
  | .sup _ f, .sup _ g, h1, h2 =>
    (fun a => match h1 (f a) ⟨a, eq_refl (f a)⟩ with
      | ⟨b, e⟩ => ⟨b, e⟩,
     fun b => match h2 (g b) ⟨b, eq_refl (g b)⟩ with
      | ⟨a, e⟩ => ⟨a, eq_symm (g b) (f a) e⟩)

def ind {P : V.{u} → Sort _} (resp : ∀ x y, EqT x y → P x → P y)
    (step : ∀ x, (∀ y, MemT y x → P y) → P x) : (x : V.{u}) → P x
  | .sup A f => step (.sup A f) (fun y m => resp (f m.1) y (eq_symm y (f m.1) m.2) (ind resp step (f m.1)))

/-! ## constructions -/

def empty : V.{u} := .sup PEmpty.{u + 1} (fun e => nomatch e)

def empty_spec (x : V.{u}) : MemT x empty → PEmpty.{1} := fun m => nomatch m.1

def pair (a b : V.{u}) : V.{u} := .sup (ULift.{u} Bool) (fun t => match t.down with | true => a | false => b)

def pair_in (x a b : V.{u}) : MemT x (pair a b) → EqT x a ⊕ EqT x b := fun ⟨t, e⟩ =>
  match t, e with
  | ⟨true⟩, e => .inl e
  | ⟨false⟩, e => .inr e

def pair_out (x a b : V.{u}) : EqT x a ⊕ EqT x b → MemT x (pair a b)
  | .inl e => ⟨⟨true⟩, e⟩
  | .inr e => ⟨⟨false⟩, e⟩

def union (a : V.{u}) : V.{u} := .sup ((i : a.I) × (a.f i).I) (fun p => (a.f p.1).f p.2)

def union_in (x a : V.{u}) (m : MemT x (union a)) : (y : V.{u}) × MemT y a × MemT x y :=
  match a, m with
  | .sup _ g, ⟨⟨i, j⟩, e⟩ => ⟨g i, mem_f (.sup _ g) i, mem_resp_l (eq_symm _ _ e) (g i) (mem_f (g i) j)⟩

def mem_idx (x : V.{u}) : (y : V.{u}) → MemT x y → (j : y.I) × EqT x (y.f j)
  | .sup _ _, m => m

def union_out (x a y : V.{u}) (my : MemT y a) (mx : MemT x y) : MemT x (union a) :=
  match a, my with
  | .sup _ g, ⟨i, e⟩ =>
    let m := mem_idx x (g i) (mem_resp_r x y (g i) e mx)
    ⟨⟨i, m.1⟩, m.2⟩

def succ (x : V.{u}) : V.{u} := union (pair x (pair x x))

def natV : Nat → V.{u}
  | 0 => empty
  | n + 1 => succ (natV n)

def omega : V.{u} := .sup (ULift.{u} Nat) (fun n => natV n.down)

def infinity_zero : MemT empty.{u} omega := ⟨⟨0⟩, eq_refl _⟩

def infinity_succ (n : Nat) : MemT (succ (natV.{u} n)) omega := ⟨⟨n + 1⟩, eq_refl _⟩

/-- separation for small type-valued properties -/
def sep (a : V.{u}) (P : V.{u} → Type u) : V.{u} := .sup ((i : a.I) × P (a.f i)) (fun p => a.f p.1)

def sep_in (P : V.{u} → Type u) (resp : ∀ x y, EqT x y → P x → P y) (x : V.{u}) :
    (a : V.{u}) → MemT x (sep a P) → MemT x a × P x
  | .sup _ g, ⟨⟨i, p⟩, e⟩ => (⟨i, e⟩, resp (g i) x (eq_symm x (g i) e) p)

def sep_out (P : V.{u} → Type u) (resp : ∀ x y, EqT x y → P x → P y) (x : V.{u}) :
    (a : V.{u}) → MemT x a → P x → MemT x (sep a P)
  | .sup _ g, ⟨i, e⟩, p => ⟨⟨i, resp x (g i) e p⟩, e⟩

/-! ## collection -/

/-- a relation respecting equality on both sides -/
structure Resp2 (φ : V.{u} → V.{u} → Type u) where
  rx : ∀ x x' y, EqT x x' → φ x y → φ x' y
  ry : ∀ x y y', EqT y y' → φ x y → φ x y'

/-- strong collection -/
def strong_collection (φ : V.{u} → V.{u} → Type u) (r : Resp2 φ) :
    (a : V.{u}) → (F : ∀ x, MemT x a → (y : V.{u}) × φ x y) →
    (b : V.{u}) × (∀ x, MemT x a → (y : V.{u}) × MemT y b × φ x y) ×
      (∀ y, MemT y b → (x : V.{u}) × MemT x a × φ x y)
  | .sup A h, F =>
    ⟨.sup A (fun i => (F (h i) ⟨i, eq_refl (h i)⟩).1),
     fun x m => ⟨(F (h m.1) ⟨m.1, eq_refl _⟩).1, ⟨m.1, eq_refl _⟩,
       r.rx (h m.1) x _ (eq_symm x (h m.1) m.2) (F (h m.1) ⟨m.1, eq_refl _⟩).2⟩,
     fun y m => ⟨h m.1, ⟨m.1, eq_refl _⟩,
       r.ry (h m.1) _ y (eq_symm y _ m.2) (F (h m.1) ⟨m.1, eq_refl _⟩).2⟩⟩

/-- subset collection: one set c collects, for every total relation from a to b,
  a subset of b on which the relation is total in both directions -/
def subset_collection : (a b : V.{u}) → (c : V.{u}) ×
    (∀ (φ : V.{u} → V.{u} → Type u), Resp2 φ → (∀ x, MemT x a → (y : V.{u}) × MemT y b × φ x y) →
      (d : V.{u}) × MemT d c × (∀ x, MemT x a → (y : V.{u}) × MemT y d × φ x y) ×
        (∀ y, MemT y d → (x : V.{u}) × MemT x a × φ x y))
  | .sup A h, .sup B k =>
    ⟨.sup (A → B) (fun g => .sup A (fun i => k (g i))), fun φ r H =>
      let g : A → B := fun i => (H (h i) ⟨i, eq_refl _⟩).2.1.1
      let yi : (i : A) → φ (h i) (k (g i)) := fun i =>
        r.ry (h i) _ (k (g i)) (H (h i) ⟨i, eq_refl _⟩).2.1.2 (H (h i) ⟨i, eq_refl _⟩).2.2
      ⟨.sup A (fun i => k (g i)), ⟨g, eq_refl _⟩,
       fun x m => ⟨k (g m.1), ⟨m.1, eq_refl _⟩, r.rx (h m.1) x _ (eq_symm x (h m.1) m.2) (yi m.1)⟩,
       fun y m => ⟨h m.1, ⟨m.1, eq_refl _⟩, r.ry (h m.1) _ y (eq_symm y _ m.2) (yi m.1)⟩⟩⟩

end CZF

end Found

#print axioms Found.CZF.eq_refl
#print axioms Found.CZF.eq_symm
#print axioms Found.CZF.eq_trans
#print axioms Found.CZF.mem_resp_l
#print axioms Found.CZF.mem_resp_r
#print axioms Found.CZF.ext
#print axioms Found.CZF.ind
#print axioms Found.CZF.pair_in
#print axioms Found.CZF.pair_out
#print axioms Found.CZF.union_in
#print axioms Found.CZF.union_out
#print axioms Found.CZF.infinity_succ
#print axioms Found.CZF.sep_in
#print axioms Found.CZF.sep_out
#print axioms Found.CZF.strong_collection
#print axioms Found.CZF.subset_collection
