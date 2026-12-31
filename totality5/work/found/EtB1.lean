/-
  T209 (Lawvere–Mitchell), direction B, part 1. found/EtB1 — an abstract
  model of Lawvere's ETCS: a category with terminal and initial objects,
  binary products and coproducts, equalizers, a subobject classifier,
  exponentials, a natural numbers object, in which 1 is a generator
  (well-pointed), which is nondegenerate and satisfies choice (epis split).
  Arrows are compared with the equality of the arrow types (no
  extensionality is used). Basic consequences: points of products, monos
  from injectivity on points, epis from surjectivity on points, splitting
  of point-surjections, 0 has no points.

  Lean 4 core only, hand-written proofs, no axioms.
-/

namespace Found

namespace ETB

structure ETCS where
  Obj : Type
  Hom : Obj → Obj → Type
  comp : {A B C : Obj} → Hom B C → Hom A B → Hom A C
  id : (A : Obj) → Hom A A
  assoc : ∀ {A B C D : Obj} (h : Hom C D) (g : Hom B C) (f : Hom A B), comp h (comp g f) = comp (comp h g) f
  id_l : ∀ {A B : Obj} (f : Hom A B), comp (id B) f = f
  id_r : ∀ {A B : Obj} (f : Hom A B), comp f (id A) = f
  one : Obj
  bang : (A : Obj) → Hom A one
  bang_u : ∀ {A : Obj} (f : Hom A one), f = bang A
  zero : Obj
  ini : (A : Obj) → Hom zero A
  ini_u : ∀ {A : Obj} (f : Hom zero A), f = ini A
  prod : Obj → Obj → Obj
  p1 : {A B : Obj} → Hom (prod A B) A
  p2 : {A B : Obj} → Hom (prod A B) B
  pair : {A B C : Obj} → Hom C A → Hom C B → Hom C (prod A B)
  p1_pair : ∀ {A B C : Obj} (f : Hom C A) (g : Hom C B), comp p1 (pair f g) = f
  p2_pair : ∀ {A B C : Obj} (f : Hom C A) (g : Hom C B), comp p2 (pair f g) = g
  pair_u : ∀ {A B C : Obj} (h : Hom C (prod A B)), h = pair (comp p1 h) (comp p2 h)
  coprod : Obj → Obj → Obj
  i1 : {A B : Obj} → Hom A (coprod A B)
  i2 : {A B : Obj} → Hom B (coprod A B)
  copair : {A B C : Obj} → Hom A C → Hom B C → Hom (coprod A B) C
  copair_i1 : ∀ {A B C : Obj} (f : Hom A C) (g : Hom B C), comp (copair f g) i1 = f
  copair_i2 : ∀ {A B C : Obj} (f : Hom A C) (g : Hom B C), comp (copair f g) i2 = g
  copair_u : ∀ {A B C : Obj} (h : Hom (coprod A B) C), h = copair (comp h i1) (comp h i2)
  eqz : {A B : Obj} → Hom A B → Hom A B → Obj
  eqm : {A B : Obj} → (f g : Hom A B) → Hom (eqz f g) A
  eq_comm : ∀ {A B : Obj} (f g : Hom A B), comp f (eqm f g) = comp g (eqm f g)
  eq_lift : ∀ {A B C : Obj} (f g : Hom A B) (h : Hom C A), comp f h = comp g h → ∃ k : Hom C (eqz f g), comp (eqm f g) k = h
  eqm_mono : ∀ {A B C : Obj} (f g : Hom A B) (k k' : Hom C (eqz f g)), comp (eqm f g) k = comp (eqm f g) k' → k = k'
  Ω : Obj
  tru : Hom one Ω
  chi : {S A : Obj} → (m : Hom S A) → (∀ {X : Obj} (f g : Hom X S), comp m f = comp m g → f = g) → Hom A Ω
  chi_comm : ∀ {S A : Obj} (m : Hom S A) (hm : ∀ {X : Obj} (f g : Hom X S), comp m f = comp m g → f = g),
    comp (chi m hm) m = comp tru (bang S)
  chi_pb : ∀ {S A : Obj} (m : Hom S A) (hm : ∀ {X : Obj} (f g : Hom X S), comp m f = comp m g → f = g)
    {X : Obj} (x : Hom X A), comp (chi m hm) x = comp tru (bang X) → ∃ y : Hom X S, comp m y = x
  chi_u : ∀ {S A : Obj} (m : Hom S A) (hm : ∀ {X : Obj} (f g : Hom X S), comp m f = comp m g → f = g)
    (χ : Hom A Ω), comp χ m = comp tru (bang S) →
    (∀ {X : Obj} (x : Hom X A), comp χ x = comp tru (bang X) → ∃ y : Hom X S, comp m y = x) → χ = chi m hm
  exp : Obj → Obj → Obj
  ev : {A B : Obj} → Hom (prod (exp B A) A) B
  cur : {A B C : Obj} → Hom (prod C A) B → Hom C (exp B A)
  ev_cur : ∀ {A B C : Obj} (f : Hom (prod C A) B), comp ev (pair (comp (cur f) p1) p2) = f
  cur_u : ∀ {A B C : Obj} (f : Hom (prod C A) B) (g : Hom C (exp B A)), comp ev (pair (comp g p1) p2) = f → g = cur f
  N : Obj
  zN : Hom one N
  sN : Hom N N
  nrec : {X : Obj} → Hom one X → Hom X X → Hom N X
  rec_z : ∀ {X : Obj} (x : Hom one X) (f : Hom X X), comp (nrec x f) zN = x
  rec_s : ∀ {X : Obj} (x : Hom one X) (f : Hom X X), comp (nrec x f) sN = comp f (nrec x f)
  rec_u : ∀ {X : Obj} (x : Hom one X) (f : Hom X X) (u : Hom N X), comp u zN = x → comp u sN = comp f u → u = nrec x f
  wp : ∀ {A B : Obj} (f g : Hom A B), (∀ x : Hom one A, comp f x = comp g x) → f = g
  nondeg : ∃ A : Obj, ∃ x y : Hom one A, x = y → False
  choice : ∀ {A B : Obj} (f : Hom A B), (∀ {C : Obj} (g h : Hom B C), comp g f = comp h f → g = h) →
    ∃ s : Hom B A, comp f s = id B

variable (E : ETCS)

namespace ETCS

def Mono {S A : E.Obj} (m : E.Hom S A) : Prop := ∀ {X : E.Obj} (f g : E.Hom X S), E.comp m f = E.comp m g → f = g

def Pt (A : E.Obj) : Type := E.Hom E.one A

theorem congrArg' {α β : Type} (f : α → β) {a b : α} (h : a = b) : f a = f b := h ▸ rfl

/-- composing with a pairing -/
theorem pair_comp {A B C D : E.Obj} (f : E.Hom C A) (g : E.Hom C B) (h : E.Hom D C) :
    E.comp (E.pair f g) h = E.pair (E.comp f h) (E.comp g h) := by
  have e := E.pair_u (E.comp (E.pair f g) h)
  rw [E.assoc, E.assoc, E.p1_pair, E.p2_pair] at e
  exact e

/-- pairs are equal when their components are -/
theorem pair_ext {A B C : E.Obj} {h h' : E.Hom C (E.prod A B)} (e1 : E.comp E.p1 h = E.comp E.p1 h')
    (e2 : E.comp E.p2 h = E.comp E.p2 h') : h = h' := by
  rw [E.pair_u h, E.pair_u h', e1, e2]

/-- the only point of 1 -/
theorem one_pt (x : E.Hom E.one E.one) : x = E.id E.one := (E.bang_u x).trans (E.bang_u (E.id E.one)).symm

theorem bang_comp {A B : E.Obj} (f : E.Hom A B) : E.comp (E.bang B) f = E.bang A := E.bang_u _

/-- injective on points gives mono -/
theorem mono_of_inj {S A : E.Obj} (m : E.Hom S A) (h : ∀ x y : E.Hom E.one S, E.comp m x = E.comp m y → x = y) :
    Mono E m := fun f g e => E.wp f g (fun x => h _ _ (by rw [E.assoc, E.assoc, e]))

/-- monos are injective on points -/
theorem inj_of_mono {S A : E.Obj} {m : E.Hom S A} (hm : Mono E m) (x y : E.Hom E.one S) (e : E.comp m x = E.comp m y) :
    x = y := hm x y e

/-- surjective on points gives epi -/
theorem epi_of_surj {A B : E.Obj} (f : E.Hom A B) (h : ∀ b : E.Hom E.one B, ∃ a, E.comp f a = b) :
    ∀ {C : E.Obj} (g k : E.Hom B C), E.comp g f = E.comp k f → g = k := fun g k e =>
  E.wp g k (fun b => match h b with
    | ⟨a, ha⟩ => by rw [← ha, E.assoc, E.assoc, e])

/-- surjections on points split -/
theorem split_of_surj {A B : E.Obj} (f : E.Hom A B) (h : ∀ b : E.Hom E.one B, ∃ a, E.comp f a = b) :
    ∃ s : E.Hom B A, E.comp f s = E.id B := E.choice f (epi_of_surj E f h)

/-- 0 has no points -/
theorem zero_no_pt (p : E.Hom E.one E.zero) : False :=
  match E.nondeg with
  | ⟨A, x, y, hne⟩ =>
    have hx : x = E.comp (E.ini A) p := by
      have e : E.comp x (E.bang E.zero) = E.ini A := E.ini_u _
      have e2 : E.comp (E.bang E.zero) p = E.id E.one := one_pt E _
      rw [← e, ← E.assoc, e2, E.id_r]
    have hy : y = E.comp (E.ini A) p := by
      have e : E.comp y (E.bang E.zero) = E.ini A := E.ini_u _
      have e2 : E.comp (E.bang E.zero) p = E.id E.one := one_pt E _
      rw [← e, ← E.assoc, e2, E.id_r]
    hne (hx.trans hy.symm)

/-- an object without points has at most one arrow to anything -/
theorem no_pt_eq {A B : E.Obj} (h : E.Hom E.one A → False) (f g : E.Hom A B) : f = g :=
  E.wp f g (fun x => (h x).elim)

/-- points of a product are pairs -/
theorem pt_pair {A B : E.Obj} (x : E.Hom E.one (E.prod A B)) : x = E.pair (E.comp E.p1 x) (E.comp E.p2 x) := E.pair_u x

end ETCS

end ETB

end Found

#print axioms Found.ETB.ETCS.pair_comp
#print axioms Found.ETB.ETCS.pair_ext
#print axioms Found.ETB.ETCS.one_pt
#print axioms Found.ETB.ETCS.bang_comp
#print axioms Found.ETB.ETCS.mono_of_inj
#print axioms Found.ETB.ETCS.inj_of_mono
#print axioms Found.ETB.ETCS.epi_of_surj
#print axioms Found.ETB.ETCS.split_of_surj
#print axioms Found.ETB.ETCS.zero_no_pt
#print axioms Found.ETB.ETCS.no_pt_eq
#print axioms Found.ETB.ETCS.pt_pair
#print axioms Found.ETB.ETCS.congrArg'
