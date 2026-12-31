/-
  T62. found/CCC — cartesian closed and locally cartesian closed categories.

  * CCC as an E-category with terminal, products, exponentials (curry/eval).
  * In any CCC: (- × b) and (b ⇒ -) are functors and (- × b) ⊣ (b ⇒ -);
    hence a monad b ⇒ (- × b) (the state monad).
  * Condition: setoids form a CCC (no axioms); for types with pointwise
    equality the standard currying respects equality iff funext holds,
    so "Fun is a CCC" is exactly the funext condition.
  * LCCC in family form: for f : I → J, the reindexing f* on families of
    setoids has a right adjoint Π_f (the dependent product ∀).

  Lean 4 core only, hand-written proofs, no axioms.

  CIC dependence: definitional structure eta (beta/eta of setdCCC are refl); not impredicative Prop.
-/
import found.Cat

namespace Found

universe u v

/-! ## Cartesian closed E-categories -/

structure CCC (C : ECat.{u, v}) where
  term : Terminal C
  prod : (a b : C.Ob) → Product C a b
  exp : C.Ob → C.Ob → C.Ob
  ev : (b c : C.Ob) → C.Hom (prod (exp b c) b).P c
  curry : {a b c : C.Ob} → C.Hom (prod a b).P c → C.Hom a (exp b c)
  curry_resp : ∀ {a b c} {h h' : C.Hom (prod a b).P c}, C.heq h h' → C.heq (curry h) (curry h')
  beta : ∀ {a b c} (h : C.Hom (prod a b).P c),
    C.heq (C.comp ((prod (exp b c) b).pair (C.comp (prod a b).p1 (curry h)) (prod a b).p2) (ev b c)) h
  eta : ∀ {a b c} (g : C.Hom a (exp b c)),
    C.heq (curry (C.comp ((prod (exp b c) b).pair (C.comp (prod a b).p1 g) (prod a b).p2) (ev b c))) g

namespace CCC
variable {C : ECat.{u, v}} (K : CCC C)

/-- `f × b` -/
def times {a a' : C.Ob} (b : C.Ob) (f : C.Hom a a') : C.Hom (K.prod a b).P (K.prod a' b).P :=
  (K.prod a' b).pair (C.comp (K.prod a b).p1 f) (K.prod a b).p2

theorem times_resp {a a' : C.Ob} (b : C.Ob) {f f' : C.Hom a a'} (h : C.heq f f') :
    C.heq (K.times b f) (K.times b f') :=
  (K.prod a' b).pair_resp (C.rcong _ h) (C.hrefl _)

theorem times_id (a b : C.Ob) : C.heq (K.times b (C.id a)) (C.id (K.prod a b).P) :=
  C.htrans ((K.prod a b).pair_resp
      (C.htrans (C.comp_id _) (C.hsymm (C.id_comp _))) (C.hsymm (C.id_comp _)))
    (C.hsymm ((K.prod a b).eta (C.id _)))

theorem times_comp {a a' a'' : C.Ob} (b : C.Ob) (f : C.Hom a a') (g : C.Hom a' a'') :
    C.heq (K.times b (C.comp f g)) (C.comp (K.times b f) (K.times b g)) := by
  have r1 : C.heq (C.comp (C.comp (K.times b f) (K.times b g)) (K.prod a'' b).p1)
      (C.comp (K.prod a b).p1 (C.comp f g)) :=
    C.htrans (C.assoc _ _ _) (C.htrans (C.rcong _ ((K.prod a'' b).beta1 _ _))
      (C.htrans (C.hsymm (C.assoc _ _ _)) (C.htrans (C.lcong ((K.prod a' b).beta1 _ _) g)
        (C.assoc _ _ _))))
  have r2 : C.heq (C.comp (C.comp (K.times b f) (K.times b g)) (K.prod a'' b).p2)
      (K.prod a b).p2 :=
    C.htrans (C.assoc _ _ _) (C.htrans (C.rcong _ ((K.prod a'' b).beta2 _ _))
      ((K.prod a' b).beta2 _ _))
  exact C.htrans ((K.prod a'' b).pair_resp (C.hsymm r1) (C.hsymm r2))
    (C.hsymm ((K.prod a'' b).eta _))

/-- the exponential transpose is unique -/
theorem curry_uniq {a b c : C.Ob} (k : C.Hom a (K.exp b c)) (h : C.Hom (K.prod a b).P c)
    (e : C.heq (C.comp (K.times b k) (K.ev b c)) h) : C.heq k (K.curry h) :=
  C.htrans (C.hsymm (K.eta k)) (K.curry_resp e)

/-- `b ⇒ g` -/
def expMap (b : C.Ob) {c c' : C.Ob} (g : C.Hom c c') : C.Hom (K.exp b c) (K.exp b c') :=
  K.curry (C.comp (K.ev b c) g)

theorem expMap_id (b c : C.Ob) : C.heq (K.expMap b (C.id c)) (C.id (K.exp b c)) :=
  C.hsymm (K.curry_uniq _ _
    (C.htrans (C.lcong (K.times_id _ b) _)
      (C.htrans (C.id_comp _) (C.hsymm (C.comp_id _)))))

theorem expMap_comp (b : C.Ob) {c c' c'' : C.Ob} (g : C.Hom c c') (g' : C.Hom c' c'') :
    C.heq (K.expMap b (C.comp g g')) (C.comp (K.expMap b g) (K.expMap b g')) :=
  C.hsymm (K.curry_uniq _ _
    (C.htrans (C.lcong (K.times_comp b _ _) _)
    (C.htrans (C.assoc _ _ _)
    (C.htrans (C.rcong _ (K.beta _))
    (C.htrans (C.hsymm (C.assoc _ _ _))
    (C.htrans (C.lcong (K.beta _) g') (C.assoc _ _ _)))))))

def prodF (b : C.Ob) : EFun C C where
  obj a := (K.prod a b).P
  map f := K.times b f
  map_resp h := K.times_resp b h
  map_id a := K.times_id a b
  map_comp f g := K.times_comp b f g

def expF (b : C.Ob) : EFun C C where
  obj c := K.exp b c
  map g := K.expMap b g
  map_resp h := K.curry_resp (C.rcong _ h)
  map_id c := K.expMap_id b c
  map_comp g g' := K.expMap_comp b g g'

/-- the defining adjunction of a CCC: `(- × b) ⊣ (b ⇒ -)` -/
def adj (b : C.Ob) : Adj (K.prodF b) (K.expF b) where
  phi h := K.curry h
  psi g := C.comp (K.times b g) (K.ev b _)
  phi_resp h := K.curry_resp h
  psi_resp h := C.lcong (K.times_resp b h) _
  phi_psi g := K.eta g
  psi_phi h := K.beta h
  nat_l _ h := C.hsymm (K.curry_uniq _ _
    (C.htrans (C.lcong (K.times_comp b _ _) _)
    (C.htrans (C.assoc _ _ _) (C.rcong _ (K.beta h)))))
  nat_r h g := C.hsymm (K.curry_uniq _ _
    (C.htrans (C.lcong (K.times_comp b _ _) _)
    (C.htrans (C.assoc _ _ _)
    (C.htrans (C.rcong _ (K.beta _))
    (C.htrans (C.hsymm (C.assoc _ _ _)) (C.lcong (K.beta h) g))))))

/-- the state monad `b ⇒ (- × b)` of any CCC -/
def stateMonad (b : C.Ob) : KMonad C := (K.adj b).monad

end CCC

/-! ## Setoids form a CCC -/

def unitS : Setd.{u} := ⟨PUnit, fun _ _ => True, fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩

def prodS (X Y : Setd.{u}) : Setd.{u} where
  car := X.car × Y.car
  eqv p q := X.eqv p.1 q.1 ∧ Y.eqv p.2 q.2
  refl p := ⟨X.refl p.1, Y.refl p.2⟩
  symm h := ⟨X.symm h.1, Y.symm h.2⟩
  trans h k := ⟨X.trans h.1 k.1, Y.trans h.2 k.2⟩

def expS (X Y : Setd.{u}) : Setd.{u} where
  car := SHom X Y
  eqv f g := ∀ x, Y.eqv (f.fn x) (g.fn x)
  refl f x := Y.refl (f.fn x)
  symm h x := Y.symm (h x)
  trans h k x := Y.trans (h x) (k x)

def setdTerminal : Terminal SetdCat.{u} where
  one := unitS
  bang _ := ⟨fun _ => PUnit.unit, fun _ => trivial⟩
  uniq _ _ := trivial

def setdProduct (X Y : Setd.{u}) : Product SetdCat.{u} X Y where
  P := prodS X Y
  p1 := ⟨Prod.fst, fun h => h.1⟩
  p2 := ⟨Prod.snd, fun h => h.2⟩
  pair f g := ⟨fun z => (f.fn z, g.fn z), fun h => ⟨f.resp h, g.resp h⟩⟩
  beta1 f _ z := X.refl (f.fn z)
  beta2 _ g z := Y.refl (g.fn z)
  eta h z := ⟨X.refl (h.fn z).1, Y.refl (h.fn z).2⟩
  pair_resp hf hg z := ⟨hf z, hg z⟩

def setdCCC : CCC SetdCat.{u} where
  term := setdTerminal
  prod := setdProduct
  exp := expS
  ev _ Z := ⟨fun p => p.1.fn p.2, fun {p q} h => Z.trans (p.1.resp h.2) (h.1 q.2)⟩
  curry {X Y _} h :=
    ⟨fun x => ⟨fun y => h.fn (x, y), fun e => h.resp ⟨X.refl x, e⟩⟩,
     fun e y => h.resp ⟨e, Y.refl y⟩⟩
  curry_resp hh x y := hh (x, y)
  beta {_ _ c} h p := c.refl (h.fn p)
  eta {_ _ c} g x y := c.refl ((g.fn x).fn y)

/-- the state monad on setoids -/
def setdState (S : Setd.{u}) : KMonad SetdCat.{u} := setdCCC.stateMonad S

/-! ## Types with pointwise equality: CCC ⇔ funext -/

def FunExt : Prop := ∀ {B C : Type u} (f g : B → C), (∀ x, f x = g x) → f = g

/-- the standard currying on `FunCat` respects the hom equivalence -/
def FunCurryResp : Prop :=
  ∀ {A B C : Type u} (h h' : A × B → C), (∀ p, h p = h' p) →
    ∀ a, (fun b => h (a, b)) = (fun b => h' (a, b))

theorem funCurryResp_iff_funext : FunCurryResp.{u} ↔ FunExt.{u} :=
  ⟨fun H _ _ f g e => H (fun p => f p.2) (fun p => g p.2) (fun p => e p.2) PUnit.unit,
   fun F _ _ _ _ _ e a => F _ _ (fun b => e (a, b))⟩

/-! ## LCCC in family form: reindexing has a right adjoint Π -/

/-- families of setoids over a type, with pointwise maps -/
def Fam (I : Type u) : ECat.{u+1, u} where
  Ob := I → Setd.{u}
  Hom X Y := (i : I) → SHom (X i) (Y i)
  heq {_ Y} f g := ∀ i x, (Y i).eqv ((f i).fn x) ((g i).fn x)
  hrefl {_ Y} f i x := (Y i).refl ((f i).fn x)
  hsymm {_ Y _ _} h i x := (Y i).symm (h i x)
  htrans {_ Y _ _ _} h k i x := (Y i).trans (h i x) (k i x)
  id _ _ := ⟨fun x => x, fun h => h⟩
  comp f g i := ⟨fun x => (g i).fn ((f i).fn x), fun h => (g i).resp ((f i).resp h)⟩
  comp_resp {_ _ Z} _ _ g _ hf hg i x := (Z i).trans ((g i).resp (hf i x)) (hg i _)
  id_comp {_ Y} f i x := (Y i).refl ((f i).fn x)
  comp_id {_ Y} f i x := (Y i).refl ((f i).fn x)
  assoc {_ _ _ W} _ _ h i _ := (W i).refl ((h i).fn _)

section Reindex
variable {I J : Type u} (f : I → J)

/-- reindexing `f*` -/
def pullF : EFun (Fam J) (Fam I) where
  obj Y i := Y (f i)
  map g i := g (f i)
  map_resp h i x := h (f i) x
  map_id Y i x := (Y (f i)).refl x
  map_comp {_ _ Z} _ g i _ := (Z (f i)).refl ((g (f i)).fn _)

/-- the dependent product `Π_f X` at `j`: sections over the fibre of `j` -/
def piS (X : I → Setd.{u}) (j : J) : Setd.{u} where
  car := (i : I) → f i = j → (X i).car
  eqv s t := ∀ i e, (X i).eqv (s i e) (t i e)
  refl s i e := (X i).refl (s i e)
  symm h i e := (X i).symm (h i e)
  trans h k i e := (X i).trans (h i e) (k i e)

def piF : EFun (Fam I) (Fam J) where
  obj X j := piS f X j
  map g _ := ⟨fun s i e => (g i).fn (s i e), fun h i e => (g i).resp (h i e)⟩
  map_resp h _ s i e := h i (s i e)
  map_id X _ s i e := (X i).refl (s i e)
  map_comp {_ _ Z} _ g _ _ i _ := (Z i).refl ((g i).fn _)

/-- transport along a fibre equation -/
def tr (Y : J → Setd.{u}) {j j' : J} (e : j = j') (y : (Y j).car) : (Y j').car := by
  cases e
  exact y

theorem tr_resp (Y : J → Setd.{u}) {j j' : J} (e : j = j') {y y' : (Y j).car}
    (h : (Y j).eqv y y') : (Y j').eqv (tr Y e y) (tr Y e y') := by
  cases e
  exact h

/-- `f* ⊣ Π_f` : reindexing has a right adjoint, the dependent product -/
def pullPiAdj : Adj (pullF f) (piF f) where
  phi {Y _} k j := ⟨fun y i e => (k i).fn (tr Y e.symm y),
                    fun h i e => (k i).resp (tr_resp Y e.symm h)⟩
  psi g i := ⟨fun y => (g (f i)).fn y i rfl, fun h => (g (f i)).resp h i rfl⟩
  phi_resp hk _ _ i _ := hk i _
  psi_resp hg i y := hg (f i) y i rfl
  phi_psi {Y X} g j y i e := by
    cases e
    exact (X i).refl _
  psi_phi {_ X} k i y := (X i).refl _
  nat_l {_ _ X} a k j y i e := by
    cases e
    exact (X i).refl _
  nat_r {_ _ X'} k g j y i e := by
    cases e
    exact (X' i).refl _

end Reindex

end Found

#print axioms Found.CCC.times_id
#print axioms Found.CCC.times_comp
#print axioms Found.CCC.curry_uniq
#print axioms Found.CCC.expMap_id
#print axioms Found.CCC.expMap_comp
#print axioms Found.CCC.prodF
#print axioms Found.CCC.expF
#print axioms Found.CCC.adj
#print axioms Found.CCC.stateMonad
#print axioms Found.setdTerminal
#print axioms Found.setdProduct
#print axioms Found.setdCCC
#print axioms Found.setdState
#print axioms Found.funCurryResp_iff_funext
#print axioms Found.Fam
#print axioms Found.pullF
#print axioms Found.piF
#print axioms Found.tr_resp
#print axioms Found.pullPiAdj
#print axioms Found.CCC.times_resp
