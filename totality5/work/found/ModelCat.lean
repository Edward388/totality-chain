/-
  T133. found/ModelCat — Quillen model structures as a parameter value on
  the category parameter C (setoid homs, no quotient).

  * Isomorphisms, 2-out-of-3 for isomorphisms (general).
  * Lifting property of a square, model structure (W, Cof, Fib): W has
    2-out-of-3 and contains identities, Cof ∩ W ⧄ Fib, Cof ⧄ Fib ∩ W,
    both factorizations.
  * Instance, for every E-category C: the trivial model structure
    (W = isomorphisms, Cof = Fib = all maps).  Its homotopy category is C.
  Known range only (simplicial/Kan instance: T134; Shulman's path: T136).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Cat

namespace Found

namespace Model

universe u v

variable {C : ECat.{u, v}}

def IsIso {a b : C.Ob} (f : C.Hom a b) : Prop :=
  ∃ g : C.Hom b a, C.heq (C.comp f g) (C.id a) ∧ C.heq (C.comp g f) (C.id b)

theorem iso_id (a : C.Ob) : IsIso (C.id a) := ⟨C.id a, C.id_comp _, C.id_comp _⟩

theorem iso_comp {a b c : C.Ob} {f : C.Hom a b} {g : C.Hom b c} (hf : IsIso f) (hg : IsIso g) :
    IsIso (C.comp f g) :=
  match hf, hg with
  | ⟨f', f1, f2⟩, ⟨g', g1, g2⟩ =>
    ⟨C.comp g' f',
     C.htrans (C.assoc _ _ _) (C.htrans (C.rcong f (C.htrans (C.hsymm (C.assoc _ _ _))
       (C.htrans (C.lcong g1 f') (C.id_comp f')))) f1),
     C.htrans (C.assoc _ _ _) (C.htrans (C.rcong g' (C.htrans (C.hsymm (C.assoc _ _ _))
       (C.htrans (C.lcong f2 g) (C.id_comp g)))) g2)⟩

theorem iso_inv_left {a b c : C.Ob} {f : C.Hom a b} {f' : C.Hom b a} {g : C.Hom b c} {h : C.Hom c a}
    (f2 : C.heq (C.comp f' f) (C.id b)) (h1 : C.heq (C.comp (C.comp f g) h) (C.id a)) :
    C.heq (C.comp g (C.comp h f)) (C.id b) :=
  C.htrans (C.hsymm (C.id_comp _)) (C.htrans (C.lcong (C.hsymm f2) _)
    (C.htrans (C.assoc _ _ _) (C.htrans (C.rcong f' (C.htrans (C.hsymm (C.assoc _ _ _))
      (C.htrans (C.hsymm (C.assoc _ _ _)) (C.htrans (C.lcong h1 f) (C.id_comp f))))) f2)))

/-- 2-out-of-3: f and f ; g isomorphisms ⇒ g isomorphism -/
theorem iso_right {a b c : C.Ob} {f : C.Hom a b} {g : C.Hom b c} (hf : IsIso f)
    (hfg : IsIso (C.comp f g)) : IsIso g :=
  match hf, hfg with
  | ⟨_, _, f2⟩, ⟨h, h1, h2⟩ => ⟨C.comp h f, iso_inv_left f2 h1, C.htrans (C.assoc _ _ _) h2⟩

/-- lifting property of i against p -/
def Lifts {a b x y : C.Ob} (i : C.Hom a b) (p : C.Hom x y) : Prop :=
  ∀ (u : C.Hom a x) (w : C.Hom b y), C.heq (C.comp u p) (C.comp i w) →
    ∃ h : C.Hom b x, C.heq (C.comp i h) u ∧ C.heq (C.comp h p) w

def Cls (C : ECat.{u, v}) : Type (max u v) := ∀ {a b : C.Ob}, C.Hom a b → Prop

structure ModelStr (C : ECat.{u, v}) where
  W : Cls C
  Cof : Cls C
  Fib : Cls C
  W_id : ∀ a, W (C.id a)
  W_comp : ∀ {a b c} {f : C.Hom a b} {g : C.Hom b c}, W f → W g → W (C.comp f g)
  W_right : ∀ {a b c} {f : C.Hom a b} {g : C.Hom b c}, W f → W (C.comp f g) → W g
  lift1 : ∀ {a b x y} {i : C.Hom a b} {p : C.Hom x y}, Cof i → W i → Fib p → Lifts i p
  lift2 : ∀ {a b x y} {i : C.Hom a b} {p : C.Hom x y}, Cof i → Fib p → W p → Lifts i p
  fact1 : ∀ {a b} (f : C.Hom a b), ∃ m, ∃ i : C.Hom a m, ∃ p : C.Hom m b,
    Cof i ∧ W i ∧ Fib p ∧ C.heq (C.comp i p) f
  fact2 : ∀ {a b} (f : C.Hom a b), ∃ m, ∃ i : C.Hom a m, ∃ p : C.Hom m b,
    Cof i ∧ Fib p ∧ W p ∧ C.heq (C.comp i p) f

theorem lift_of_iso_left {a b x y : C.Ob} {i : C.Hom a b} (p : C.Hom x y) (hi : IsIso i) : Lifts i p :=
  fun u w e => match hi with
  | ⟨j, i1, i2⟩ =>
    ⟨C.comp j u,
     C.htrans (C.hsymm (C.assoc _ _ _)) (C.htrans (C.lcong i1 u) (C.id_comp u)),
     C.htrans (C.assoc _ _ _) (C.htrans (C.rcong j e)
       (C.htrans (C.hsymm (C.assoc _ _ _)) (C.htrans (C.lcong i2 w) (C.id_comp w))))⟩

theorem lift_of_iso_right {a b x y : C.Ob} (i : C.Hom a b) {p : C.Hom x y} (hp : IsIso p) : Lifts i p :=
  fun u w e => match hp with
  | ⟨q, p1, p2⟩ =>
    ⟨C.comp w q,
     C.htrans (C.hsymm (C.assoc _ _ _)) (C.htrans (C.lcong (C.hsymm e) q)
       (C.htrans (C.assoc _ _ _) (C.htrans (C.rcong u p1) (C.comp_id u)))),
     C.htrans (C.assoc _ _ _) (C.htrans (C.rcong w p2) (C.comp_id w))⟩

/-- every E-category carries the trivial model structure -/
def trivialModel (C : ECat.{u, v}) : ModelStr C where
  W := fun f => IsIso f
  Cof := fun _ => True
  Fib := fun _ => True
  W_id a := iso_id a
  W_comp hf hg := iso_comp hf hg
  W_right hf hfg := iso_right hf hfg
  lift1 _ hi _ := lift_of_iso_left _ hi
  lift2 _ _ hp := lift_of_iso_right _ hp
  fact1 f := ⟨_, C.id _, f, True.intro, iso_id _, True.intro, C.id_comp f⟩
  fact2 f := ⟨_, f, C.id _, True.intro, True.intro, iso_id _, C.comp_id f⟩

end Model

end Found

#print axioms Found.Model.iso_comp
#print axioms Found.Model.iso_right
#print axioms Found.Model.lift_of_iso_left
#print axioms Found.Model.lift_of_iso_right
#print axioms Found.Model.trivialModel
#print axioms Found.Model.iso_id
#print axioms Found.Model.iso_inv_left
