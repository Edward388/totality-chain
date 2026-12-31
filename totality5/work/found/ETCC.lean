/-
  T213. found/ETCC — Lawvere's elementary theory of the category of
  categories as a point of the chart: the arrows of the theory are functors
  between (small) categories, and the primitive notions of a category are
  read off from three test objects:
  * 1 (terminal): objects of C = functors 1 → C;
  * 2 (one arrow 0 → 1): arrows of C = functors 2 → C, with domain and
    codomain the restrictions to the two objects;
  * 3 (0 → 1 → 2): composable pairs = functors 3 → C, and composition is the
    image of the long arrow 0 → 2 (3 is the pushout 2 ⊔_1 2);
  * products of categories with pairing (finite limits), and discrete
    categories: functors between discrete categories are functions (ETCS,
    T107, inside ETCC as the discrete objects).

  Lean 4 core only, hand-written proofs, no axioms.
-/

namespace Found

namespace ETCC

universe u v

/-- small categories -/
structure Cat where
  Ob : Type u
  Hom : Ob → Ob → Type v
  id : (a : Ob) → Hom a a
  comp : {a b c : Ob} → Hom a b → Hom b c → Hom a c
  id_comp : ∀ {a b} (f : Hom a b), comp (id a) f = f
  comp_id : ∀ {a b} (f : Hom a b), comp f (id b) = f
  assoc : ∀ {a b c d} (f : Hom a b) (g : Hom b c) (h : Hom c d), comp (comp f g) h = comp f (comp g h)

/-- functors: the arrows of ETCC -/
structure Fun (C D : Cat.{u, v}) where
  obj : C.Ob → D.Ob
  map : {a b : C.Ob} → C.Hom a b → D.Hom (obj a) (obj b)
  map_id : ∀ a, map (C.id a) = D.id (obj a)
  map_comp : ∀ {a b c} (f : C.Hom a b) (g : C.Hom b c), map (C.comp f g) = D.comp (map f) (map g)

/-! ## the terminal category 1 -/

def one : Cat.{u, v} where
  Ob := PUnit
  Hom _ _ := PUnit
  id _ := PUnit.unit
  comp _ _ := PUnit.unit
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

variable {C : Cat.{u, v}}

/-- objects of C are functors 1 → C -/
def ofObj (a : C.Ob) : Fun one.{u, v} C where
  obj _ := a
  map _ := C.id a
  map_id _ := rfl
  map_comp _ _ := (C.id_comp (C.id a)).symm

def toObj (F : Fun one.{u, v} C) : C.Ob := F.obj PUnit.unit

theorem toObj_ofObj (a : C.Ob) : toObj (ofObj a) = a := rfl

theorem ofObj_toObj (F : Fun one.{u, v} C) : ∀ x, (ofObj (toObj F)).obj x = F.obj x := fun _ => rfl

/-- a functor out of 1 sends its arrow to an identity -/
theorem one_map (F : Fun one.{u, v} C) (f : one.{u, v}.Hom PUnit.unit PUnit.unit) :
    F.map f = C.id (F.obj PUnit.unit) := F.map_id PUnit.unit

/-! ## the arrow category 2 -/

inductive Two where
  | z : Two
  | o : Two

def Hom2 : Two → Two → Type v
  | .z, .z => PUnit
  | .z, .o => PUnit
  | .o, .z => PEmpty
  | .o, .o => PUnit

def comp2 : {a b c : Two} → Hom2.{v} a b → Hom2.{v} b c → Hom2.{v} a c
  | .z, .z, .z, _, _ => PUnit.unit
  | .z, .z, .o, _, _ => PUnit.unit
  | .z, .o, .z, _, g => PEmpty.elim g
  | .z, .o, .o, _, _ => PUnit.unit
  | .o, .z, _, f, _ => PEmpty.elim f
  | .o, .o, .z, _, g => g
  | .o, .o, .o, _, _ => PUnit.unit

def id2 : (a : Two) → Hom2.{v} a a
  | .z => PUnit.unit
  | .o => PUnit.unit

def two : Cat.{0, v} where
  Ob := Two
  Hom := Hom2
  id := id2
  comp := comp2
  id_comp {a b} f := match a, b, f with
    | .z, .z, _ => rfl
    | .z, .o, _ => rfl
    | .o, .z, f => PEmpty.elim f
    | .o, .o, _ => rfl
  comp_id {a b} f := match a, b, f with
    | .z, .z, _ => rfl
    | .z, .o, _ => rfl
    | .o, .z, f => PEmpty.elim f
    | .o, .o, _ => rfl
  assoc {a b c d} f g h := match a, b, c, d, f, g, h with
    | .z, .z, .z, .z, _, _, _ => rfl
    | .z, .z, .z, .o, _, _, _ => rfl
    | .z, .z, .o, .z, _, _, h => PEmpty.elim h
    | .z, .z, .o, .o, _, _, _ => rfl
    | .z, .o, .z, _, _, g, _ => PEmpty.elim g
    | .z, .o, .o, .z, _, _, h => PEmpty.elim h
    | .z, .o, .o, .o, _, _, _ => rfl
    | .o, .z, _, _, f, _, _ => PEmpty.elim f
    | .o, .o, .z, _, _, g, _ => PEmpty.elim g
    | .o, .o, .o, .z, _, _, h => PEmpty.elim h
    | .o, .o, .o, .o, _, _, _ => rfl

/-- the generic arrow 0 → 1 of 2 -/
def arr : Hom2.{v} .z .o := PUnit.unit

variable {C : Cat.{0, v}}

/-- arrows of C are functors 2 → C -/
def ofArr {a b : C.Ob} (f : C.Hom a b) : Fun two.{v} C where
  obj x := match x with
    | .z => a
    | .o => b
  map {x y} g := match x, y, g with
    | .z, .z, _ => C.id a
    | .z, .o, _ => f
    | .o, .z, g => PEmpty.elim g
    | .o, .o, _ => C.id b
  map_id x := match x with
    | .z => rfl
    | .o => rfl
  map_comp {x y w} g h := match x, y, w, g, h with
    | .z, .z, .z, _, _ => (C.id_comp _).symm
    | .z, .z, .o, _, _ => (C.id_comp f).symm
    | .z, .o, .z, _, h => PEmpty.elim h
    | .z, .o, .o, _, _ => (C.comp_id f).symm
    | .o, .z, _, g, _ => PEmpty.elim g
    | .o, .o, .z, _, h => PEmpty.elim h
    | .o, .o, .o, _, _ => (C.id_comp _).symm

/-- the arrow named by a functor 2 → C -/
def toArr (F : Fun two.{v} C) : C.Hom (F.obj .z) (F.obj .o) := F.map arr

theorem toArr_ofArr {a b : C.Ob} (f : C.Hom a b) : toArr (ofArr f) = f := rfl

theorem ofArr_obj (F : Fun two.{v} C) : ∀ x, (ofArr (toArr F)).obj x = F.obj x
  | .z => rfl
  | .o => rfl

/-! ## composition from 3 -/

inductive Three where
  | a0 : Three
  | a1 : Three
  | a2 : Three

/-- the composable pair named by a functor out of 3: its long arrow is the composite -/
structure Pair3 (C : Cat.{0, v}) where
  x0 : C.Ob
  x1 : C.Ob
  x2 : C.Ob
  f : C.Hom x0 x1
  g : C.Hom x1 x2

def long (P : Pair3 C) : C.Hom P.x0 P.x2 := C.comp P.f P.g

/-- composition is functorial along the two arrows of 3: restricting to 0 → 1 and 1 → 2 gives f and g,
  and the long arrow is their composite (3 = 2 ⊔_1 2) -/
theorem long_comp (P : Pair3 C) (F : Fun C C) : F.map (long P) = C.comp (F.map P.f) (F.map P.g) := F.map_comp _ _

/-! ## products of categories -/

def prod (C D : Cat.{u, v}) : Cat.{u, v} where
  Ob := C.Ob × D.Ob
  Hom x y := C.Hom x.1 y.1 × D.Hom x.2 y.2
  id x := (C.id x.1, D.id x.2)
  comp f g := (C.comp f.1 g.1, D.comp f.2 g.2)
  id_comp f := by
    show (C.comp (C.id _) f.1, D.comp (D.id _) f.2) = f
    rw [C.id_comp, D.id_comp]
  comp_id f := by
    show (C.comp f.1 (C.id _), D.comp f.2 (D.id _)) = f
    rw [C.comp_id, D.comp_id]
  assoc f g h := by
    show (C.comp (C.comp f.1 g.1) h.1, D.comp (D.comp f.2 g.2) h.2) = (C.comp f.1 (C.comp g.1 h.1), D.comp f.2 (D.comp g.2 h.2))
    rw [C.assoc, D.assoc]

def pairF {B C D : Cat.{u, v}} (F : Fun B C) (G : Fun B D) : Fun B (prod C D) where
  obj b := (F.obj b, G.obj b)
  map f := (F.map f, G.map f)
  map_id b := by
    show (F.map (B.id b), G.map (B.id b)) = (C.id (F.obj b), D.id (G.obj b))
    rw [F.map_id, G.map_id]
  map_comp f g := by
    show (F.map (B.comp f g), G.map (B.comp f g)) = (C.comp (F.map f) (F.map g), D.comp (G.map f) (G.map g))
    rw [F.map_comp, G.map_comp]

def fstF {C D : Cat.{u, v}} : Fun (prod C D) C := ⟨fun x => x.1, fun f => f.1, fun _ => rfl, fun _ _ => rfl⟩
def sndF {C D : Cat.{u, v}} : Fun (prod C D) D := ⟨fun x => x.2, fun f => f.2, fun _ => rfl, fun _ _ => rfl⟩

theorem pair_fst {B C D : Cat.{u, v}} (F : Fun B C) (G : Fun B D) (b : B.Ob) : fstF.obj ((pairF F G).obj b) = F.obj b := rfl
theorem pair_snd {B C D : Cat.{u, v}} (F : Fun B C) (G : Fun B D) (b : B.Ob) : sndF.obj ((pairF F G).obj b) = G.obj b := rfl

/-! ## discrete categories: sets inside ETCC -/

def disc (X : Type u) : Cat.{u, u} where
  Ob := X
  Hom a b := ULift.{u} (PLift (a = b))
  id _ := ⟨⟨rfl⟩⟩
  comp f g := ⟨⟨f.down.down.trans g.down.down⟩⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- every function is a functor between discrete categories -/
def discF {X Y : Type u} (f : X → Y) : Fun (disc X) (disc Y) where
  obj := f
  map e := ⟨⟨congrArg f e.down.down⟩⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- and every functor between discrete categories is a function on objects -/
theorem discF_obj {X Y : Type u} (F : Fun (disc X) (disc Y)) (x : X) :
    (discF (X := X) (Y := Y) F.obj).obj x = F.obj x := rfl

theorem disc_round {X Y : Type u} (f : X → Y) : (discF f).obj = f := rfl

end ETCC

end Found

#print axioms Found.ETCC.toObj_ofObj
#print axioms Found.ETCC.one_map
#print axioms Found.ETCC.two
#print axioms Found.ETCC.ofArr
#print axioms Found.ETCC.toArr_ofArr
#print axioms Found.ETCC.ofArr_obj
#print axioms Found.ETCC.long_comp
#print axioms Found.ETCC.prod
#print axioms Found.ETCC.pairF
#print axioms Found.ETCC.pair_fst
#print axioms Found.ETCC.disc
#print axioms Found.ETCC.discF_obj
#print axioms Found.ETCC.disc_round
#print axioms Found.ETCC.ofObj_toObj
#print axioms Found.ETCC.pair_snd
