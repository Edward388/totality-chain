/-
  T61. found/Cat — category theory inside the frame (setoid hom-sets).

  * identity and composite functors, natural transformations, vertical composite
  * setoid-valued presheaves, representables, the Yoneda lemma, Yoneda is
    full (every natural map between representables is composition with a map)
  * terminal objects (unique up to iso), binary products; Fun has both
  * adjunctions in hom-set form: unit, counit, triangle identities
  * Kleisli monads; every adjunction gives a monad; Option is a monad on Fun

  Lean 4 core only, hand-written proofs, no axioms.

  CIC dependence: definitional structure eta (Prod, PUnit: the rfl proofs in funProduct, funTerminal).
-/
import found.Base

namespace Found

universe u v u' v' u'' v'' w

namespace ECat
variable (C : ECat.{u, v})

theorem lcong {a b c : C.Ob} {f f' : C.Hom a b} (h : C.heq f f') (g : C.Hom b c) :
    C.heq (C.comp f g) (C.comp f' g) := C.comp_resp h (C.hrefl g)

theorem rcong {a b c : C.Ob} (f : C.Hom a b) {g g' : C.Hom b c} (h : C.heq g g') :
    C.heq (C.comp f g) (C.comp f g') := C.comp_resp (C.hrefl f) h

/-- the hom-set of `a` and `b` as a setoid -/
def homS (a b : C.Ob) : Setd.{v} :=
  ⟨C.Hom a b, C.heq, C.hrefl, fun h => C.hsymm h, fun h k => C.htrans h k⟩

end ECat

/-! ## Functors and natural transformations -/

def EFun.idF (C : ECat.{u, v}) : EFun C C where
  obj a := a
  map f := f
  map_resp h := h
  map_id a := C.hrefl (C.id a)
  map_comp f g := C.hrefl (C.comp f g)

def EFun.compF {C : ECat.{u, v}} {D : ECat.{u', v'}} {E : ECat.{u'', v''}}
    (F : EFun C D) (G : EFun D E) : EFun C E where
  obj a := G.obj (F.obj a)
  map f := G.map (F.map f)
  map_resp h := G.map_resp (F.map_resp h)
  map_id a := E.htrans (G.map_resp (F.map_id a)) (G.map_id _)
  map_comp f g := E.htrans (G.map_resp (F.map_comp f g)) (G.map_comp _ _)

structure NatTr {C : ECat.{u, v}} {D : ECat.{u', v'}} (F G : EFun C D) where
  app : (a : C.Ob) → D.Hom (F.obj a) (G.obj a)
  nat : ∀ {a b} (f : C.Hom a b),
    D.heq (D.comp (F.map f) (app b)) (D.comp (app a) (G.map f))

section NT
variable {C : ECat.{u, v}} {D : ECat.{u', v'}}

def NatTr.idT (F : EFun C D) : NatTr F F where
  app a := D.id (F.obj a)
  nat f := D.htrans (D.comp_id (F.map f)) (D.hsymm (D.id_comp (F.map f)))

def NatTr.vcomp {F G H : EFun C D} (α : NatTr F G) (β : NatTr G H) : NatTr F H where
  app a := D.comp (α.app a) (β.app a)
  nat {a b} f :=
    D.htrans (D.hsymm (D.assoc (F.map f) (α.app b) (β.app b)))
    (D.htrans (D.lcong (α.nat f) (β.app b))
    (D.htrans (D.assoc (α.app a) (G.map f) (β.app b))
    (D.htrans (D.rcong (α.app a) (β.nat f))
      (D.hsymm (D.assoc (α.app a) (β.app a) (H.map f))))))

theorem NatTr.idT_vcomp {F G : EFun C D} (α : NatTr F G) (a : C.Ob) :
    D.heq ((NatTr.vcomp (NatTr.idT F) α).app a) (α.app a) := D.id_comp (α.app a)

theorem NatTr.vcomp_assoc {F G H K : EFun C D} (α : NatTr F G) (β : NatTr G H)
    (γ : NatTr H K) (a : C.Ob) :
    D.heq ((NatTr.vcomp (NatTr.vcomp α β) γ).app a) ((NatTr.vcomp α (NatTr.vcomp β γ)).app a) :=
  D.assoc _ _ _

end NT

/-! ## Presheaves of setoids and the Yoneda lemma -/

structure Psh (C : ECat.{u, v}) where
  obj : C.Ob → Setd.{w}
  map : {a b : C.Ob} → C.Hom a b → (obj b).car → (obj a).car
  map_eqv : ∀ {a b} (f : C.Hom a b) {x y}, (obj b).eqv x y → (obj a).eqv (map f x) (map f y)
  map_resp : ∀ {a b} {f g : C.Hom a b} (x : (obj b).car), C.heq f g → (obj a).eqv (map f x) (map g x)
  map_id : ∀ a x, (obj a).eqv (map (C.id a) x) x
  map_comp : ∀ {a b c} (f : C.Hom a b) (g : C.Hom b c) x,
    (obj a).eqv (map (C.comp f g) x) (map f (map g x))

structure PNat {C : ECat.{u, v}} (P Q : Psh.{u, v, w} C) where
  app : (a : C.Ob) → (P.obj a).car → (Q.obj a).car
  app_eqv : ∀ a {x y}, (P.obj a).eqv x y → (Q.obj a).eqv (app a x) (app a y)
  nat : ∀ {a b} (f : C.Hom a b) x, (Q.obj a).eqv (app a (P.map f x)) (Q.map f (app b x))

section Yoneda
variable {C : ECat.{u, v}}

/-- the representable presheaf `Hom(-, c)` -/
def yo (C : ECat.{u, v}) (c : C.Ob) : Psh.{u, v, v} C where
  obj a := C.homS a c
  map f g := C.comp f g
  map_eqv f _ _ h := C.rcong f h
  map_resp x h := C.lcong h x
  map_id _ x := C.id_comp x
  map_comp f g x := C.assoc f g x

variable {c : C.Ob} {P : Psh.{u, v, v} C}

def yoFwd (α : PNat (yo C c) P) : (P.obj c).car := α.app c (C.id c)

def yoBwd (x : (P.obj c).car) : PNat (yo C c) P where
  app _ g := P.map g x
  app_eqv _ _ _ h := P.map_resp x h
  nat f g := P.map_comp f g x

/-- Yoneda, one way round -/
theorem yoneda_fwd_bwd (x : (P.obj c).car) : (P.obj c).eqv (yoFwd (yoBwd (P := P) x)) x :=
  P.map_id c x

/-- Yoneda, the other way round -/
theorem yoneda_bwd_fwd (α : PNat (yo C c) P) (a : C.Ob) (g : C.Hom a c) :
    (P.obj a).eqv ((yoBwd (yoFwd α)).app a g) (α.app a g) :=
  (P.obj a).trans ((P.obj a).symm (α.nat g (C.id c))) (α.app_eqv a (C.comp_id g))

theorem yoFwd_resp {α β : PNat (yo C c) P}
    (h : ∀ a g, (P.obj a).eqv (α.app a g) (β.app a g)) :
    (P.obj c).eqv (yoFwd α) (yoFwd β) := h c (C.id c)

theorem yoBwd_resp {x y : (P.obj c).car} (h : (P.obj c).eqv x y) (a : C.Ob) (g : C.Hom a c) :
    (P.obj a).eqv ((yoBwd (P := P) x).app a g) ((yoBwd (P := P) y).app a g) :=
  P.map_eqv g h

/-- the Yoneda embedding is full -/
theorem yoneda_full {a c : C.Ob} (α : PNat (yo C a) (yo C c)) :
    ∃ f : C.Hom a c, ∀ b (g : C.Hom b a), C.heq (α.app b g) (C.comp g f) :=
  ⟨yoFwd α, fun b g => C.hsymm (yoneda_bwd_fwd α b g)⟩

/-- the Yoneda embedding is faithful -/
theorem yoneda_faithful {a c : C.Ob} (f f' : C.Hom a c)
    (h : ∀ b (g : C.Hom b a), C.heq (C.comp g f) (C.comp g f')) : C.heq f f' :=
  C.htrans (C.hsymm (C.id_comp f)) (C.htrans (h a (C.id a)) (C.id_comp f'))

end Yoneda

/-! ## Limits: terminal objects and binary products -/

structure Terminal (C : ECat.{u, v}) where
  one : C.Ob
  bang : (a : C.Ob) → C.Hom a one
  uniq : ∀ {a} (f : C.Hom a one), C.heq f (bang a)

theorem Terminal.unique_iso {C : ECat.{u, v}} (T S : Terminal C) :
    C.heq (C.comp (S.bang T.one) (T.bang S.one)) (C.id T.one) :=
  C.htrans (T.uniq _) (C.hsymm (T.uniq (C.id T.one)))

structure Product (C : ECat.{u, v}) (a b : C.Ob) where
  P : C.Ob
  p1 : C.Hom P a
  p2 : C.Hom P b
  pair : {x : C.Ob} → C.Hom x a → C.Hom x b → C.Hom x P
  beta1 : ∀ {x} (f : C.Hom x a) (g : C.Hom x b), C.heq (C.comp (pair f g) p1) f
  beta2 : ∀ {x} (f : C.Hom x a) (g : C.Hom x b), C.heq (C.comp (pair f g) p2) g
  eta : ∀ {x} (h : C.Hom x P), C.heq h (pair (C.comp h p1) (C.comp h p2))
  pair_resp : ∀ {x} {f f' : C.Hom x a} {g g' : C.Hom x b},
    C.heq f f' → C.heq g g' → C.heq (pair f g) (pair f' g')

/-- two products of the same pair are isomorphic -/
theorem Product.unique_iso {C : ECat.{u, v}} {a b : C.Ob} (X Y : Product C a b) :
    C.heq (C.comp (Y.pair X.p1 X.p2) (X.pair Y.p1 Y.p2)) (C.id X.P) := by
  have k1 : C.heq (C.comp (C.comp (Y.pair X.p1 X.p2) (X.pair Y.p1 Y.p2)) X.p1) X.p1 :=
    C.htrans (C.assoc _ _ _) (C.htrans (C.rcong _ (X.beta1 _ _)) (Y.beta1 _ _))
  have k2 : C.heq (C.comp (C.comp (Y.pair X.p1 X.p2) (X.pair Y.p1 Y.p2)) X.p2) X.p2 :=
    C.htrans (C.assoc _ _ _) (C.htrans (C.rcong _ (X.beta2 _ _)) (Y.beta2 _ _))
  have e1 := X.eta (C.comp (Y.pair X.p1 X.p2) (X.pair Y.p1 Y.p2))
  have e2 := X.eta (C.id X.P)
  exact C.htrans e1 (C.htrans (X.pair_resp k1 k2)
    (C.hsymm (C.htrans e2 (X.pair_resp (C.id_comp X.p1) (C.id_comp X.p2)))))

def funTerminal : Terminal FunCat.{u} where
  one := PUnit
  bang _ := fun _ => PUnit.unit
  uniq _ _ := rfl

def funProduct (A B : Type u) : Product FunCat.{u} A B where
  P := A × B
  p1 := Prod.fst
  p2 := Prod.snd
  pair f g := fun x => (f x, g x)
  beta1 _ _ _ := rfl
  beta2 _ _ _ := rfl
  eta _ _ := rfl
  pair_resp hf hg x := join (ap (fun y => (y, _)) (hf x)) (ap (fun z => (_, z)) (hg x))

/-! ## Adjunctions -/

structure Adj {C : ECat.{u, v}} {D : ECat.{u', v'}} (F : EFun C D) (G : EFun D C) where
  phi : {a : C.Ob} → {b : D.Ob} → D.Hom (F.obj a) b → C.Hom a (G.obj b)
  psi : {a : C.Ob} → {b : D.Ob} → C.Hom a (G.obj b) → D.Hom (F.obj a) b
  phi_resp : ∀ {a b} {k k' : D.Hom (F.obj a) b}, D.heq k k' → C.heq (phi k) (phi k')
  psi_resp : ∀ {a b} {g g' : C.Hom a (G.obj b)}, C.heq g g' → D.heq (psi g) (psi g')
  phi_psi : ∀ {a b} (g : C.Hom a (G.obj b)), C.heq (phi (psi g)) g
  psi_phi : ∀ {a b} (k : D.Hom (F.obj a) b), D.heq (psi (phi k)) k
  nat_l : ∀ {a a' b} (f : C.Hom a' a) (k : D.Hom (F.obj a) b),
    C.heq (phi (D.comp (F.map f) k)) (C.comp f (phi k))
  nat_r : ∀ {a b b'} (k : D.Hom (F.obj a) b) (g : D.Hom b b'),
    C.heq (phi (D.comp k g)) (C.comp (phi k) (G.map g))

namespace Adj
variable {C : ECat.{u, v}} {D : ECat.{u', v'}} {F : EFun C D} {G : EFun D C} (A : Adj F G)

def unit (a : C.Ob) : C.Hom a (G.obj (F.obj a)) := A.phi (D.id (F.obj a))
def counit (b : D.Ob) : D.Hom (F.obj (G.obj b)) b := A.psi (C.id (G.obj b))

theorem phi_eq {a b} (k : D.Hom (F.obj a) b) : C.heq (A.phi k) (C.comp (A.unit a) (G.map k)) :=
  C.htrans (A.phi_resp (D.hsymm (D.id_comp k))) (A.nat_r _ k)

theorem psi_nat_l {a a' b} (f : C.Hom a' a) (h : C.Hom a (G.obj b)) :
    D.heq (A.psi (C.comp f h)) (D.comp (F.map f) (A.psi h)) := by
  have e : C.heq (A.phi (D.comp (F.map f) (A.psi h))) (C.comp f h) :=
    C.htrans (A.nat_l f (A.psi h)) (C.rcong f (A.phi_psi h))
  exact D.htrans (A.psi_resp (C.hsymm e)) (A.psi_phi _)

theorem psi_nat_r {a b b'} (g : C.Hom a (G.obj b)) (k : D.Hom b b') :
    D.heq (A.psi (C.comp g (G.map k))) (D.comp (A.psi g) k) := by
  have e : C.heq (A.phi (D.comp (A.psi g) k)) (C.comp g (G.map k)) :=
    C.htrans (A.nat_r (A.psi g) k) (C.lcong (A.phi_psi g) (G.map k))
  exact D.htrans (A.psi_resp (C.hsymm e)) (A.psi_phi _)

theorem psi_eq {a b} (g : C.Hom a (G.obj b)) : D.heq (A.psi g) (D.comp (F.map g) (A.counit b)) :=
  D.htrans (A.psi_resp (C.hsymm (C.comp_id g))) (A.psi_nat_l g _)

/-- first triangle identity -/
theorem triangle_F (a : C.Ob) :
    D.heq (D.comp (F.map (A.unit a)) (A.counit (F.obj a))) (D.id (F.obj a)) :=
  D.htrans (D.hsymm (A.psi_eq (A.unit a))) (A.psi_phi _)

/-- second triangle identity -/
theorem triangle_G (b : D.Ob) :
    C.heq (C.comp (A.unit (G.obj b)) (G.map (A.counit b))) (C.id (G.obj b)) :=
  C.htrans (C.hsymm (A.phi_eq (A.counit b))) (A.phi_psi _)

end Adj

/-! ## Monads -/

structure KMonad (C : ECat.{u, v}) where
  T : C.Ob → C.Ob
  ret : (a : C.Ob) → C.Hom a (T a)
  bind : {a b : C.Ob} → C.Hom a (T b) → C.Hom (T a) (T b)
  bind_resp : ∀ {a b} {k k' : C.Hom a (T b)}, C.heq k k' → C.heq (bind k) (bind k')
  left : ∀ {a b} (k : C.Hom a (T b)), C.heq (C.comp (ret a) (bind k)) k
  right : ∀ a, C.heq (bind (ret a)) (C.id (T a))
  assoc : ∀ {a b c} (k : C.Hom a (T b)) (l : C.Hom b (T c)),
    C.heq (C.comp (bind k) (bind l)) (bind (C.comp k (bind l)))

/-- every adjunction gives a monad `G ∘ F` -/
def Adj.monad {C : ECat.{u, v}} {D : ECat.{u', v'}} {F : EFun C D} {G : EFun D C}
    (A : Adj F G) : KMonad C where
  T a := G.obj (F.obj a)
  ret := A.unit
  bind k := G.map (A.psi k)
  bind_resp h := G.map_resp (A.psi_resp h)
  left k := C.htrans (C.hsymm (A.phi_eq (A.psi k))) (A.phi_psi k)
  right _ := C.htrans (G.map_resp (A.psi_phi _)) (G.map_id _)
  assoc k l := C.htrans (C.hsymm (G.map_comp _ _)) (G.map_resp (D.hsymm (A.psi_nat_r k (A.psi l))))

def optionBind {A B : Type u} (k : A → Option B) : Option A → Option B
  | none => none
  | some a => k a

/-- `Option` is a monad on the category of functions -/
def optionMonad : KMonad FunCat.{u} where
  T := Option
  ret _ := some
  bind := optionBind
  bind_resp h x := by
    cases x with
    | none => rfl
    | some a => exact h a
  left _ _ := rfl
  right _ x := by
    cases x with
    | none => rfl
    | some _ => rfl
  assoc _ _ x := by
    cases x with
    | none => rfl
    | some _ => rfl

end Found

#print axioms Found.EFun.idF
#print axioms Found.EFun.compF
#print axioms Found.NatTr.idT
#print axioms Found.NatTr.vcomp
#print axioms Found.NatTr.idT_vcomp
#print axioms Found.NatTr.vcomp_assoc
#print axioms Found.yo
#print axioms Found.yoneda_fwd_bwd
#print axioms Found.yoneda_bwd_fwd
#print axioms Found.yoFwd_resp
#print axioms Found.yoBwd_resp
#print axioms Found.yoneda_full
#print axioms Found.yoneda_faithful
#print axioms Found.Terminal.unique_iso
#print axioms Found.Product.unique_iso
#print axioms Found.funTerminal
#print axioms Found.funProduct
#print axioms Found.Adj.phi_eq
#print axioms Found.Adj.psi_nat_l
#print axioms Found.Adj.psi_nat_r
#print axioms Found.Adj.psi_eq
#print axioms Found.Adj.triangle_F
#print axioms Found.Adj.triangle_G
#print axioms Found.Adj.monad
#print axioms Found.optionMonad
#print axioms Found.ECat.lcong
#print axioms Found.ECat.rcong
