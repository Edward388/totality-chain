/-
  T60. found/Base — the base of the one frame.

  * The A = A chain (OneChain C0–C6): rule, join, rev, ap, Iso.
  * E-categories: categories whose hom-sets carry an equivalence relation
    (a setoid), so that no quotient (Quot.sound) and no funext is needed.
  * Three instances: the path groupoid of a type (the A = A chain is a
    groupoid), the category of setoids, the category of types and functions
    (pointwise equality), the category of types and relations.
  * RelFunCat: the graph functor Fun → Rel, faithful, and the functions are
    exactly the total single-valued relations (one direction constructive,
    the other with a unique-choice witness given as data).

  Lean 4 core only, hand-written proofs, no axioms.

  CIC dependence: proof irrelevance of Eq (path equivalence in PathCat set to True = UIP), structure eta.
-/

namespace Found

universe u v w

/-! ## The A = A chain -/

section Chain
variable {A : Type u} {B : Type v}

theorem rule {a : A} (G : (x : A) → a = x → Prop) (h : G a rfl) :
    ∀ (x : A) (p : a = x), G x p := by
  intro x p
  cases p
  exact h

theorem join {a x y : A} (p : a = x) (q : x = y) : a = y := by
  cases q
  exact p

theorem rev {a x : A} (p : a = x) : x = a := by
  cases p
  rfl

theorem ap (f : A → B) {a x : A} (p : a = x) : f a = f x := by
  cases p
  rfl

theorem join_id {a x : A} (p : a = x) : join p rfl = p := rfl
theorem id_join {a x : A} (p : a = x) : join rfl p = p := rfl
theorem join_assoc {a x y z : A} (p : a = x) (q : x = y) (r : y = z) :
    join (join p q) r = join p (join q r) := rfl
theorem join_rev {a x : A} (p : a = x) : join p (rev p) = rfl := rfl
theorem ap_join (f : A → B) {a x y : A} (p : a = x) (q : x = y) :
    ap f (join p q) = join (ap f p) (ap f q) := rfl

structure Iso (α : Type u) (β : Type v) where
  fwd : α → β
  bwd : β → α
  left : ∀ a, bwd (fwd a) = a
  right : ∀ b, fwd (bwd b) = b

def Iso.refl (α : Type u) : Iso α α := ⟨fun a => a, fun a => a, fun _ => rfl, fun _ => rfl⟩

def Iso.symm {α : Type u} {β : Type v} (e : Iso α β) : Iso β α :=
  ⟨e.bwd, e.fwd, e.right, e.left⟩

def Iso.trans {α : Type u} {β : Type v} {γ : Type w} (e : Iso α β) (f : Iso β γ) : Iso α γ :=
  ⟨fun a => f.fwd (e.fwd a), fun c => e.bwd (f.bwd c),
   fun a => join (ap e.bwd (f.left (e.fwd a))) (e.left a),
   fun c => join (ap f.fwd (e.right (f.bwd c))) (f.right c)⟩

end Chain

/-! ## Setoids and E-categories -/

structure Setd where
  car : Type u
  eqv : car → car → Prop
  refl : ∀ a, eqv a a
  symm : ∀ {a b}, eqv a b → eqv b a
  trans : ∀ {a b c}, eqv a b → eqv b c → eqv a c

/-- A category whose hom-sets are setoids. -/
structure ECat where
  Ob : Type u
  Hom : Ob → Ob → Type v
  heq : {a b : Ob} → Hom a b → Hom a b → Prop
  hrefl : ∀ {a b} (f : Hom a b), heq f f
  hsymm : ∀ {a b} {f g : Hom a b}, heq f g → heq g f
  htrans : ∀ {a b} {f g h : Hom a b}, heq f g → heq g h → heq f h
  id : (a : Ob) → Hom a a
  comp : {a b c : Ob} → Hom a b → Hom b c → Hom a c
  comp_resp : ∀ {a b c} {f f' : Hom a b} {g g' : Hom b c},
    heq f f' → heq g g' → heq (comp f g) (comp f' g')
  id_comp : ∀ {a b} (f : Hom a b), heq (comp (id a) f) f
  comp_id : ∀ {a b} (f : Hom a b), heq (comp f (id b)) f
  assoc : ∀ {a b c d} (f : Hom a b) (g : Hom b c) (h : Hom c d),
    heq (comp (comp f g) h) (comp f (comp g h))

/-- A functor between E-categories, respecting the hom equivalences. -/
structure EFun (C : ECat.{u, v}) (D : ECat.{u', v'}) where
  obj : C.Ob → D.Ob
  map : {a b : C.Ob} → C.Hom a b → D.Hom (obj a) (obj b)
  map_resp : ∀ {a b} {f g : C.Hom a b}, C.heq f g → D.heq (map f) (map g)
  map_id : ∀ a, D.heq (map (C.id a)) (D.id (obj a))
  map_comp : ∀ {a b c} (f : C.Hom a b) (g : C.Hom b c),
    D.heq (map (C.comp f g)) (D.comp (map f) (map g))

def EFun.Faithful {C : ECat.{u, v}} {D : ECat.{u', v'}} (F : EFun C D) : Prop :=
  ∀ {a b} (f g : C.Hom a b), D.heq (F.map f) (F.map g) → C.heq f g

/-! ## Instance 1: the A = A chain is a groupoid -/

def PathCat (A : Type u) : ECat.{u, 0} where
  Ob := A
  Hom a b := PLift (a = b)
  heq _ _ := True
  hrefl _ := trivial
  hsymm _ := trivial
  htrans _ _ := trivial
  id _ := ⟨rfl⟩
  comp p q := ⟨join p.down q.down⟩
  comp_resp _ _ := trivial
  id_comp _ := trivial
  comp_id _ := trivial
  assoc _ _ _ := trivial

/-- every path has an inverse: the groupoid law, from `rev` -/
theorem PathCat.inv {A : Type u} {a b : A} (p : (PathCat A).Hom a b) :
    ∃ q : (PathCat A).Hom b a, (PathCat A).heq ((PathCat A).comp p q) ((PathCat A).id a) :=
  ⟨⟨rev p.down⟩, trivial⟩

/-- `ap` is a functor between path groupoids -/
def PathCat.apF {A : Type u} {B : Type v} (f : A → B) : EFun (PathCat A) (PathCat B) where
  obj := f
  map p := ⟨ap f p.down⟩
  map_resp _ := trivial
  map_id _ := trivial
  map_comp _ _ := trivial

/-! ## Instance 2: setoids -/

structure SHom (X Y : Setd.{u}) where
  fn : X.car → Y.car
  resp : ∀ {a a'}, X.eqv a a' → Y.eqv (fn a) (fn a')

def SetdCat : ECat.{u+1, u} where
  Ob := Setd.{u}
  Hom := SHom
  heq {_ b} f g := ∀ x, b.eqv (f.fn x) (g.fn x)
  hrefl {_ b} f x := b.refl (f.fn x)
  hsymm {_ b} _ _ h x := b.symm (h x)
  htrans {_ b} _ _ _ h k x := b.trans (h x) (k x)
  id _ := ⟨fun x => x, fun h => h⟩
  comp f g := ⟨fun x => g.fn (f.fn x), fun h => g.resp (f.resp h)⟩
  comp_resp {_ _ c} _ _ g _ hf hg x := c.trans (g.resp (hf x)) (hg _)
  id_comp {_ b} f x := b.refl (f.fn x)
  comp_id {_ b} f x := b.refl (f.fn x)
  assoc {_ _ _ d} _ _ h _ := d.refl (h.fn _)

/-! ## Instance 3: types and functions (pointwise equality, no funext) -/

def FunCat : ECat.{u+1, u} where
  Ob := Type u
  Hom A B := A → B
  heq f g := ∀ x, f x = g x
  hrefl _ _ := rfl
  hsymm h x := rev (h x)
  htrans h k x := join (h x) (k x)
  id _ := fun x => x
  comp f g := fun x => g (f x)
  comp_resp {_ _ _} _ f' g _ hf hg x := join (ap g (hf x)) (hg (f' x))
  id_comp _ _ := rfl
  comp_id _ _ := rfl
  assoc _ _ _ _ := rfl

/-! ## Instance 4: types and relations (pointwise ↔, no propext) -/

def RelCat : ECat.{u+1, u} where
  Ob := Type u
  Hom A B := A → B → Prop
  heq R S := ∀ a b, R a b ↔ S a b
  hrefl _ _ _ := Iff.rfl
  hsymm h a b := (h a b).symm
  htrans h k a b := (h a b).trans (k a b)
  id _ := fun a b => a = b
  comp R S := fun a c => ∃ b, R a b ∧ S b c
  comp_resp hR hS a c :=
    ⟨fun ⟨b, r, s⟩ => ⟨b, (hR a b).mp r, (hS b c).mp s⟩,
     fun ⟨b, r, s⟩ => ⟨b, (hR a b).mpr r, (hS b c).mpr s⟩⟩
  id_comp _ a b :=
    ⟨fun ⟨_, e, r⟩ => by cases e; exact r, fun r => ⟨a, rfl, r⟩⟩
  comp_id _ a b :=
    ⟨fun ⟨_, r, e⟩ => by cases e; exact r, fun r => ⟨b, r, rfl⟩⟩
  assoc _ _ _ a d :=
    ⟨fun ⟨c, ⟨b, r, s⟩, t⟩ => ⟨b, r, c, s, t⟩,
     fun ⟨b, r, c, s, t⟩ => ⟨c, ⟨b, r, s⟩, t⟩⟩

/-! ## RelFunCat: functions are the total single-valued relations -/

def graph {A : Type u} {B : Type u} (f : A → B) : A → B → Prop := fun a b => f a = b

def Graph : EFun FunCat.{u} RelCat.{u} where
  obj A := A
  map f := graph f
  map_resp {_ _} _ _ h a _ :=
    ⟨fun e => join (rev (h a)) e, fun e => join (h a) e⟩
  map_id _ _ _ := Iff.rfl
  map_comp f g a _ :=
    ⟨fun e => ⟨f a, rfl, e⟩, fun ⟨_, e1, e2⟩ => join (ap g e1) e2⟩

theorem Graph_faithful : EFun.Faithful Graph.{u} :=
  fun _ g h x => (h x (g x)).mpr rfl

def Total {A B : Type u} (R : A → B → Prop) : Prop := ∀ a, ∃ b, R a b
def SingleValued {A B : Type u} (R : A → B → Prop) : Prop :=
  ∀ a b b', R a b → R a b' → b = b'

theorem graph_total {A B : Type u} (f : A → B) : Total (graph f) := fun a => ⟨f a, rfl⟩

theorem graph_single {A B : Type u} (f : A → B) : SingleValued (graph f) :=
  fun _ _ _ e e' => join (rev e) e'

/-- the converse: a single-valued relation with a chosen witness (data, i.e. a
  `Σ`-type rather than `∃`, so no choice) is the graph of a function -/
theorem rel_is_graph {A B : Type u} (R : A → B → Prop) (hs : SingleValued R)
    (w : (a : A) → {b : B // R a b}) :
    RelCat.heq (graph (fun a => (w a).val)) R :=
  fun a b => ⟨fun e => by cases e; exact (w a).property,
              fun r => hs a _ _ (w a).property r⟩

/-- the map back and forth is the identity up to the hom equivalence -/
theorem graph_witness_roundtrip {A B : Type u} (f : A → B) :
    FunCat.heq (fun a => (⟨f a, rfl⟩ : {b : B // graph f a b}).val) f :=
  fun _ => rfl

end Found

#print axioms Found.rule
#print axioms Found.join
#print axioms Found.rev
#print axioms Found.ap
#print axioms Found.join_assoc
#print axioms Found.Iso.trans
#print axioms Found.PathCat
#print axioms Found.PathCat.inv
#print axioms Found.PathCat.apF
#print axioms Found.SetdCat
#print axioms Found.FunCat
#print axioms Found.RelCat
#print axioms Found.Graph
#print axioms Found.Graph_faithful
#print axioms Found.graph_total
#print axioms Found.graph_single
#print axioms Found.rel_is_graph
#print axioms Found.graph_witness_roundtrip
#print axioms Found.join_id
#print axioms Found.id_join
#print axioms Found.join_rev
#print axioms Found.ap_join
